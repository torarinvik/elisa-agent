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
    empty: bool

extend IndexedPages:
    private:
        # Zero denotes an empty selection on a nonempty page.
        def column_size(batch: RecordBatch&, window: PayloadWindow, capacity: usize) -> usize error[RootError] can[Abort.Panic]:
            raise RootError.Exhausted if window.start < 0 or batch.values.count > capacity
            return 0 if window.first >= window.stop
            for value in batch.values |total: usize = 0| -> total:
                length = value.payload[window.first:window.stop].len
                return 0 if length == 0
                raise RootError.Exhausted if length > (9223372036854775807 - window.start).usize() - total
                total += length

        def payload_column(batch: RecordBatch&, window: PayloadWindow, size: usize, ends: mutable view[i64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            data: mutable darray[u8] = []
            data <- data.reserve(size)
            for index, value in batch.values.enumerate() |data, ends| -> data:
                data <- data.extend(value.payload[window.first:window.stop])
                ends[index] <- window.start + data.count.i64()

    public:
        # Equal windows share the left column. Validate both windows and all
        # metadata before publishing either set of cumulative offsets.
        def lookup_columns(path: cstr, name: view[u8], references: darray[sview]&, left: PayloadWindow, right: PayloadWindow, left_ends: mutable view[i64], right_ends: mutable view[i64], budget: usize, payload_bytes: usize) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batch = try lookup_text_records(path, name, references, budget, payload_bytes) can Global{Read,Write}
            for value in batch.values:
                try validate_metadata(&value)
            shared = left.first == right.first and left.stop == right.stop and left.start == right.start
            left_size = try column_size(&batch, left, left_ends.len)
            right_size: usize =
                if shared:
                    left_size
                else:
                    try column_size(&batch, right, right_ends.len)
            return PayloadColumns{left: [], right: [], count: 0, missing: batch.missing, empty: batch.values.count > 0} if left_size == 0 or right_size == 0
            PayloadColumns{
                left: payload_column(&batch, left, left_size, left_ends),
                right: [] if shared else payload_column(&batch, right, right_size, right_ends),
                count: batch.values.count,
                missing: batch.missing,
                empty: false
            }
