"""
Many steps as one. A run of steps that only append to their channels leaves the same store as a single frame with what
survives the last of them, which is staged once instead of once a step. Where a step might be refused on the way, or
where the order of the steps could show, the steps are staged one by one.
"""

# What a run writes to one channel, which held pages up to POSITION before, if any.
struct ChannelRun:
    name: view[u8]
    writes: mutable darray[ChannelWrite]
    before: mutable i64
    least: mutable u64

struct StepRun:
    channels: mutable darray[ChannelRun]
    # The channels with pages in the order their first pages claim them.
    claims: mutable darray[usize]
    clock: mutable u64

extend IndexedPages:
    private:
        # Whether no single step could be refused for want of room, even if all its pages were kept.
        def run_fits(directory: PageDirectory&, catalog: ChannelCatalog, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize) -> bool can[Abort.Panic]:
            entries, bytes, staged =
                for step in steps |entries: usize = directory.entries.count, bytes: usize = 0, staged: usize = 0| -> (entries, bytes, staged):
                    staged += 72
                    for batch in step.batches |entries, bytes, staged|:
                        entries += 1 + 2 * batch.writes.count
                        staged += 26 + batch.name.len
                        for row in batch.writes |bytes, staged|:
                            bytes += row.bytes.len + row.key.len
                            staged += row.bytes.len + row.key.len + 2
            staged < staging_bytes and staged < budget and bytes.u64() <= catalog.capacity - catalog.used and entries <= (budget - 16) / 40

        # Where a run keeps a channel, or how many it keeps. LIKELY is the place to look at first.
        def run_place(run: StepRun&, name: view[u8], likely: usize) -> usize can[Abort.Panic]:
            return likely if likely < run.channels.count and same_bytes(run.channels[likely].name, name)
            while place < run.channels.count and not same_bytes(run.channels[place].name, name) |place: usize = 0| -> place:
                place += 1

        # Whether a batch only appends to its channel, and lets go of all that the steps before it did. Of several pages
        # none may be too old already, since how far a channel came then depends on the step.
        def continues(channel: ChannelRun&, batch: ChannelBatch) -> bool can[Abort.Panic]:
            return false if batch.change_pin or batch.before < channel.before
            for row in batch.writes |appended: bool = true, least: u64 = channel.least| -> appended:
                appended <- appended and row.address >= least and row.address < 0x7fffffffffffffff and (row.keyed or row.key.len == 0) and (batch.writes.count == 1 or row.address.i64() >= batch.before)
                least <- row.address + 1 if appended else least

        # Go on with a run, if this step only appends too.
        def joined(stream: mutable void&, directory: PageDirectory&, catalog: ChannelCatalog, run: mutable StepRun&, step: ChannelStep&, budget: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return false if step.clock < run.clock
            run.clock <- step.clock
            for index, batch in step.batches.enumerate() |stream, run|:
                for prior in step.batches[0:index]:
                    return false if same_bytes(prior.name, batch.name)
                place: usize = run_place(run, batch.name, index)
                if place == run.channels.count:
                    found: NamedChannel = try named_channel(stream, directory, catalog.channels, batch.name, budget, batch.name[0:0])
                    run.channels.push(ChannelRun{name: batch.name, writes: [], before: batch.before, least: 0 if found.number == 0 else found.position + 1})
                return false if not continues(&run.channels[place], batch)
                if batch.writes.count > 0 and run.channels[place].writes.count == 0:
                    run.claims.push(place)
                run.channels[place].before <- batch.before
                for row in batch.writes |run|:
                    run.channels[place].least <- row.address + 1
                    run.channels[place].writes.push(row)
            true

        # What a run leaves in one channel. The last page tells how far the channel came, even where none survives.
        def settled_batch(channel: ChannelRun&) -> ChannelBatch can[Memory.Allocate, Abort.Panic]:
            first: usize =
                while place + 1 < channel.writes.count and channel.writes[place].address.i64() < channel.before |place: usize = 0| -> place:
                    place += 1
            ChannelBatch{name: channel.name, writes: [row for row in channel.writes[first:channel.writes.count]], before: channel.before}

        # The one step that the steps come to, or none where they have to be staged one by one.
        def merged_steps(stream: mutable void&, directory: PageDirectory&, catalog: ChannelCatalog, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize) -> darray[ChannelStep] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return [] if steps.count < 2 or budget < 64 or not run_fits(directory, catalog, steps, budget, staging_bytes)
            run: mutable StepRun = StepRun{channels: [], claims: [], clock: directory.clock}
            for step in steps |stream, run|:
                return [] if not (try joined(stream, directory, catalog, &run, &step, budget))
            silent: darray[usize] = [place for place, channel in run.channels.enumerate() if channel.writes.count == 0 and channel.before > 0]
            batches: darray[ChannelBatch] =
                for places in [run.claims, silent] |batches: darray[ChannelBatch] = []| -> batches:
                    for place in places |batches|:
                        batches.push(settled_batch(&run.channels[place]))
            [ChannelStep{clock: run.clock, batches: batches}]
