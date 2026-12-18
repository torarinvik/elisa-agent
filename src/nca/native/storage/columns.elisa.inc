# A window is clipped independently for each verified record. Offsets
# continue from the caller's preceding pages.
struct PayloadWindow:
    first: usize
    stop: usize
    start: i64

struct PayloadColumns:
    left: darray[u8]
    right: darray[u8]
    count: usize
    missing: bool
    next_window: usize
    empty: bool

extend IndexedPages:
    private:
        def relative_window(window: PayloadWindow, origin: usize) -> PayloadWindow:
            requires origin <= window.first
            PayloadWindow{
                first: window.first - origin,
                stop: window.stop - origin if window.stop > origin else 0,
                start: window.start
            }

        # Zero denotes an empty selection on a nonempty page.
        def column_size(batch: RecordPayloadBatch&, window: PayloadWindow, capacity: usize) -> usize error[RootError] can[Abort.Panic]:
            raise RootError.Exhausted if window.start < 0 or batch.values.count > capacity
            return 0 if window.first >= window.stop
            for value in batch.values |total: usize = 0| -> total:
                length = value[window.first:window.stop].len
                return 0 if length == 0
                raise RootError.Exhausted if length > (9223372036854775807 - window.start).usize() - total
                total += length

        def payload_column(batch: RecordPayloadBatch&, window: PayloadWindow, size: usize, ends: mutable view[i64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            data: mutable darray[u8] = []
            data <- data.reserve(size)
            for index, value in batch.values.enumerate() |data, ends| -> data:
                data <- data.extend(value[window.first:window.stop])
                ends[index] <- window.start + data.count.i64()

        def packed_columns(batch: RecordPayloadBatch&, left: PayloadWindow, right: PayloadWindow, shared: bool, left_ends: mutable view[i64], right_ends: mutable view[i64]) -> PayloadColumns error[RootError] can[Memory.Allocate, Abort.Panic]:
            left_size = try column_size(batch, left, left_ends.len)
            right_size: usize =
                if shared:
                    left_size
                else:
                    try column_size(batch, right, right_ends.len)
            return PayloadColumns{left: [], right: [], count: 0, missing: batch.missing, next_window: 0, empty: batch.values.count > 0} if left_size == 0 or right_size == 0
            PayloadColumns{
                left: payload_column(batch, left, left_size, left_ends),
                right: [] if shared else payload_column(batch, right, right_size, right_ends),
                count: batch.values.count,
                missing: batch.missing,
                next_window: batch.next_window,
                empty: false
            }

    public:
        def lookup_columns(path: cstr, name: view[u8], references: darray[sview]&, left: PayloadWindow, right: PayloadWindow, left_ends: mutable view[i64], right_ends: mutable view[i64], budget: usize, payload_bytes: usize) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try lookup_columns(path, name, references[:], left, right, left_ends, right_ends, budget, payload_bytes) can Global{Read,Write}

        # Equal windows share the left column. Validate both windows and all
        # metadata before publishing either set of cumulative offsets.
        def lookup_columns(path: cstr, name: view[u8], references: view[sview], left: PayloadWindow, right: PayloadWindow, left_ends: mutable view[i64], right_ends: mutable view[i64], budget: usize, payload_bytes: usize) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            origin: usize = left.first if left.first < right.first else right.first
            stop: usize = left.stop if left.stop > right.stop else right.stop
            can RecordReferenceSource with TextReferences(references):
                can RecordCodec::Projection[darray[u8]] with RecordCodec::PayloadSpan(origin, stop):
                    values, missing, next_window = try lookup_ordered[darray[u8]](path, name, references.len, budget, payload_bytes) can Global{Read,Write}
                    batch = RecordPayloadBatch{values: values, missing: missing, next_window: next_window}
                    # Rebasing can collapse distinct empty windows to the same bounds.
                    shared = left.first == right.first and left.stop == right.stop and left.start == right.start
                    return try packed_columns(&batch, relative_window(left, origin), relative_window(right, origin), shared, left_ends, right_ends)
