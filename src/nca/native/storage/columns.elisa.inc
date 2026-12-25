# A part of a record's bytes: from `first` to before `stop`, as far as they go.
struct BytesPart:
    first: usize = 0
    stop: usize = 9223372036854775807

# One part of the bytes of several records, end to end, and where that of each ends.
struct BytesColumn:
    bytes: darray[u8]
    ends: darray[i64]

struct RecordColumns:
    # One for each part.
    columns: darray[BytesColumn]
    count: usize
    # The first record that has nothing in one of the parts, or null.
    empty: usize?
    missing: bool
    next_window: usize

extend IndexedPages:
    private:
        # A part of each record, of whose bytes these are those from `origin` on.
        def part_column(values: view[darray[u8]], part: BytesPart, origin: usize) -> BytesColumn can[Memory.Allocate, Abort.Panic]:
            for value in values |bytes: darray[u8] = [], ends: darray[i64] = []| -> BytesColumn{bytes: bytes, ends: ends}:
                bytes.extend(value[part.first - origin:part.stop - origin]) if part.stop > part.first
                ends.push(bytes.count.i64())

        def first_empty(columns: view[BytesColumn], count: usize) -> usize? can[Abort.Panic]:
            for place in 0..<count:
                return place if any column in columns where column.ends[place] == (column.ends[place - 1] if place > 0 else 0)
            null

    public:
        # Parts of the records that go by these references, read once for all parts.
        def lookup_parts(path: cstr, name: view[u8], references: view[sview], parts: view[BytesPart], budget: usize, payload_bytes: usize) -> RecordColumns error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            origin: usize = (min(least, part.first) for part in parts with least: usize = 9223372036854775807)
            stop: usize = (max(most, part.stop) for part in parts with most: usize = 0)
            can RecordReferenceSource with TextReferences(references):
                can RecordCodec::Projection[darray[u8]] with RecordCodec::PayloadSpan(origin, stop):
                    values, missing, next_window = try lookup_ordered[darray[u8]](path, name, references.len, budget, payload_bytes)
                    columns: darray[BytesColumn] = [part_column(values[:], part, origin) for part in parts]
                    return RecordColumns{columns: columns, empty: first_empty(columns[:], values.count), count: values.count, missing: missing, next_window: next_window}
