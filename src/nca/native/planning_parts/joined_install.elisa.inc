# Owned workspace for flat joins. Each retry reuses the same column
# owners. The layout describes the initialized prefixes on success.
module JoinedInstallation:
    private:
        struct Request:
            arities: view[i64]
            program: view[i64]
            ends: view[i64]
            available: view[i64]
            charges: view[f64]

        # The layout of the installed graph, the caller's columns grown until it fits or the budget is spent.
        def installed(request: Request, capacity: usize, maximum: usize, columns: mutable Columns&) -> InstalledGraph error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            columns.pool.resize(capacity)
            columns.records.resize(capacity)
            columns.origins.resize(capacity / 2)
            columns.outputs.resize(capacity / 2)
            columns.limits.resize(capacity / 2)
            columns.inputs.resize(capacity)
            columns.prices.resize(capacity / 2)
            result: InstalledGraph error[PlanningError] = Specialize::install(request.arities, request.program, request.ends, request.available, request.charges, columns.pool[:], columns.records[:], columns.origins[:], columns.outputs[:], columns.limits[:], columns.inputs[:], columns.prices[:])
            catch result:
                layout:
                    layout
                PlanningError.ResourceLimit if capacity < maximum:
                    try installed(request, min(2 * capacity, maximum), maximum, columns)
                error failure:
                    raise failure

    public:
        struct Columns:
            pool: mutable darray[i64] = []
            records: mutable darray[i64] = []
            origins: mutable darray[i64] = []
            outputs: mutable darray[i64] = []
            limits: mutable darray[i64] = []
            inputs: mutable darray[i64] = []
            prices: mutable darray[f64] = []

        def install(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], charges: view[f64], budget: i64) -> (layout: InstalledGraph, columns: Columns) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidWorkspace if budget < 0 or budget.usize().u64() != budget.u64()
            # The budget bounds the combined word capacity of the term pool
            # and the records, as it does for the caller-supplied installer.
            columns: mutable Columns = Columns{}
            layout: InstalledGraph = |columns|
                maximum: usize = budget.usize() / (2 * size_of(i64))
                estimate: usize = 4 * (min(program.len, maximum) + min(available.len, maximum))
                try installed(Request{arities: arities, program: program, ends: ends, available: available, charges: charges}, min(maximum, max(64, estimate)), maximum, &columns)
            (layout, columns)

# The Python binding transfers the initialized native-endian column prefixes
# in one byte buffer. The standalone installer above keeps typed columns.
struct PackedJoinedGraph:
    layout: InstalledGraph
    columns: darray[u8]

# The bytes written; a column that does not fit what is left of the buffer is refused.
def append_joined_bytes[T](destination: mutable view[u8], source: view[T]) -> usize error[PlanningError] can[Abort.Panic, Unsafe.PointerCast]:
    raise PlanningError.InvalidWorkspace if source.len > destination.len / size_of(T)
    return 0 if source.len == 0
    count: usize = source.len * size_of(T)
    _ = memcpy((&destination[0]).cast[mutable void&], (&source[0]).cast[void&], count)
    count

def install_joined(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], charges: view[f64], budget: i64) -> PackedJoinedGraph error[PlanningError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    layout, columns = try JoinedInstallation::install(arities, program, ends, available, charges, budget)
    bytes: mutable darray[u8] =
        words: usize = layout.terms.usize() + layout.records.usize() + 4 * layout.rules.usize() + layout.ports.usize()
        raise PlanningError.ResourceLimit if words > 0x7FFFFFFFFFFFFFFF.usize() / size_of(i64)
        [0 for _ in 0..<(words * size_of(i64))]
    _ =
        offset: mutable usize = try append_joined_bytes(bytes[:], columns.pool[:layout.terms])
        offset += try append_joined_bytes(bytes[offset:], columns.records[:layout.records])
        offset += try append_joined_bytes(bytes[offset:], columns.origins[:layout.rules])
        offset += try append_joined_bytes(bytes[offset:], columns.outputs[:layout.rules])
        offset += try append_joined_bytes(bytes[offset:], columns.limits[:layout.rules])
        offset += try append_joined_bytes(bytes[offset:], columns.inputs[:layout.ports])
        _ = try append_joined_bytes(bytes[offset:], columns.prices[:layout.rules])
    PackedJoinedGraph{layout: layout, columns: bytes}
