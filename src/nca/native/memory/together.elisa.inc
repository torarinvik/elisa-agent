"""
What is used together (THEORY §85.4): for each item the ones it was used with and how often. An item is named by two
numbers, as a page is by its channel and step. Counts are kept for the items used last.
"""
include "./ledger.elisa.inc"

struct PartnerCount:
    channel: i64
    address: i64
    count: mutable i64

# Up to PARTNERS partners are given, each in at least SHARE of the item's uses and LEAST times. ITEMS items keep their
# counts, and of the items of one use no more than the first MOST are counted.
struct TogetherLimits:
    partners: i64
    share: f64
    least: i64
    items: i64
    most: i64

struct TogetherTable:
    ledger: mutable PageLedger
    # The partners of each row of the ledger, in the order that breaks ties.
    partners: mutable darray[darray[PartnerCount]]

module Together:
    private:
        def same(partner: PartnerCount, item: PartnerCount) -> bool:
            partner.channel == item.channel and partner.address == item.address

        # The place of an item among others, or how many there are.
        def place_of(items: view[PartnerCount], item: PartnerCount) -> usize can[Abort.Panic]:
            while place < items.len and not same(items[place], item) |place: usize = 0| -> place:
                place += 1

        # The most frequent LIMIT of them, the earlier first among equals.
        def leading(counts: view[PartnerCount], limit: i64) -> darray[PartnerCount] can[Memory.Allocate, Abort.Panic]:
            taken: mutable darray[bool] = [false for _ in counts]
            for _ in 0..<(limit if limit < counts.len.i64() else counts.len.i64()) |taken, best: darray[PartnerCount] = []| -> best:
                chosen: usize =
                    for place, partner in counts.enumerate() |chosen: usize = counts.len| -> chosen:
                        chosen <- place if not taken[place] and (chosen == counts.len or partner.count > counts[chosen].count)
                taken[chosen] <- true
                best.push(counts[chosen])

        # Count one more use beside this partner.
        def noted(partners: mutable darray[PartnerCount]&, partner: PartnerCount) -> void can[Memory.Allocate, Abort.Panic]:
            place: usize = place_of(partners[:], partner)
            if place < partners.count:
                partners[place].count <- partners[place].count + 1
            else:
                partners.push(PartnerCount{channel: partner.channel, address: partner.address, count: 1})

        # Count one item's use beside the others.
        def used(table: mutable TogetherTable&, item: PartnerCount, items: view[PartnerCount], limits: TogetherLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            row: i64 =
                known: i64 = PageLedgers::held_row(&table.ledger, item.channel, item.address)
                known if known >= 0 else PageLedgers::hold(&table.ledger, item.channel, item.address, 0)
            PageLedgers::read(&table.ledger, row, 0)
            if row == table.partners.count.i64():
                table.partners.push([])
            for other in items |table|:
                noted(&table.partners[row], other) if not same(other, item)
            if table.partners[row].count.i64() > 4 * limits.partners:
                kept: usize = shortened(table, row, 2 * limits.partners)
                while table.partners[row].count > kept |table|:
                    _ = table.partners[row].pop()

        # Put a row's most frequent LIMIT partners first, and say how many there are.
        def shortened(table: mutable TogetherTable&, row: i64, limit: i64) -> usize can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                best: darray[PartnerCount] = leading(table.partners[row][:], limit)
                for place, partner in best.enumerate() |table|:
                    table.partners[row][place] <- partner
                return best.count

    public:
        def empty() -> TogetherTable can[Memory.Allocate]:
            TogetherTable{ledger: PageLedgers::empty(), partners: []}

        # Count items that were used together, given in the order of their use.
        def counted(table: mutable TogetherTable&, items: view[ReadPage], limits: TogetherLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                distinct: darray[PartnerCount] =
                    for item in items |distinct: darray[PartnerCount] = []| -> distinct:
                        break if distinct.count.i64() >= limits.most
                        partner: PartnerCount = PartnerCount{channel: item.channel, address: item.address, count: 0}
                        if place_of(distinct[:], partner) == distinct.count:
                            distinct.push(partner)
                for place in 0..<distinct.count |table|:
                    used(table, distinct[place], distinct[:], limits)
            while table.ledger.held.count > limits.items |table|:
                oldest: i64 = table.ledger.held.first
                table.partners[oldest].clear()
                PageLedgers::leave(&table.ledger, oldest, 0)

        # The partners of an item, the most frequent first.
        def partners_of(table: TogetherTable&, channel: i64, address: i64, limits: TogetherLimits) -> darray[ReadPage] can[Memory.Allocate, Abort.Panic]:
            row: i64 = PageLedgers::held_row(&table.ledger, channel, address)
            return [] if row < 0
            uses: i64 = table.ledger.rows[row].use.reads
            [ReadPage{channel: partner.channel, address: partner.address} for partner in leading(table.partners[row][:], limits.partners) if partner.count >= limits.least and partner.count.f64() >= limits.share * uses.f64()]

        # Every item that has counts or is another's partner, some of them more than once.
        def known(table: TogetherTable&) -> darray[ReadPage] can[Memory.Allocate, Abort.Panic]:
            for row in PageLedgers::in_order(&table.ledger) |items: darray[ReadPage] = []| -> items:
                items.push(ReadPage{channel: table.ledger.rows[row].channel, address: table.ledger.rows[row].address})
                for partner in table.partners[row] |items|:
                    items.push(ReadPage{channel: partner.channel, address: partner.address})
