struct CompiledStructures:
    graphs: i64
    cells: i64
    children: darray[i64]
    ends: darray[i64]
    parents: darray[i64]
    members: darray[i64]

# Search prefixes of the same cardinality-then-lexicographic family
# product used by the reference. A cycle in a prefix survives every
# completion, so no choices below that prefix need to be visited.
module CausalGraphs:
    private:
        def parent_id(rank: i64, child: i64) -> i64:
            rank if rank < child else rank + 1

        def following(child: i64, count: i64, capacity: i64, degrees: mutable view[i64], ranks: mutable view[i64]) -> bool can[Abort.Panic]:
            size: i64 = degrees[child]
            base: i64 = child * capacity
            if size < 0:
                degrees[child] <- 0
                true
            else:
                pivot: i64 =
                    for index in 0..<size |pivot: mutable i64 = -1| -> pivot:
                        pivot <- index if ranks[base + index] < count - 1 - size + index
                if pivot >= 0:
                    for index in pivot..<size |ranks, rank: mutable i64 = ranks[base + pivot] + 1|:
                        ranks[base + index] <- rank
                        rank += 1
                    true
                elif size < capacity:
                    degrees[child] <- size + 1
                    for index in 0..<(size + 1) |ranks|:
                        ranks[base + index] <- index
                    true
                else:
                    false

        def cycles(child: i64, capacity: i64, degrees: view[i64], ranks: view[i64], visited: mutable view[u8], pending: mutable view[i64]) -> bool can[Abort.Panic]:
            if degrees[child] == 0:
                false
            else:
                for variable in 0..<visited.len.i64() |visited|:
                    visited[variable] <- 0
                pending[0] <- child
                for scan in 0..<visited.len.i64() |visited, pending, length: mutable i64 = 1|:
                    break if scan >= length
                    variable: i64 = pending[scan]
                    for rank in ranks[variable * capacity:variable * capacity + degrees[variable]] |visited, pending, length|:
                        parent: i64 = parent_id(rank, variable)
                        return true if parent == child
                        if visited[parent] == 0 and parent < child:
                            visited[parent] <- 1
                            pending[length] <- parent
                            length += 1
                false

    public:
        # The family of a child with these parents in this order, or -1.
        def existing(child: i64, wanted: view[i64], children: view[i64], ends: view[i64], parents: view[i64]) -> i64 can[Abort.Panic]:
            for family, subject in children.enumerate():
                if child == subject:
                    first: i64 = 0 if family == 0 else ends[family - 1]
                    if wanted.len.i64() == ends[family] - first:
                        return family if not (any index in 0..<wanted.len.i64() where wanted[index] != parents[first + index])
            -1

        # The first result cell is the number of leaves (including the
        # single empty graph when count is zero). Each leaf contains one
        # degree-prefixed list of parent IDs per variable.
        def enumerate(count: i64, most_parents: i64, max_graphs: i64) -> darray[i64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if count < 0 or most_parents < 0
            raise CausalError.ResourceLimit if max_graphs < 1 or count > 1152921504606846975
            capacity: i64 =
                others: i64 = count - 1 if count > 0 else 0
                most_parents if most_parents < others else others
            raise CausalError.ResourceLimit if capacity > 1152921504606846975 / (count if count > 0 else 1)
            while child >= 0 |child: mutable i64 = 0, visited: mutable darray[u8] = [0 for _ in 0..<count], pending: mutable darray[i64] = [0 for _ in 0..<count], degrees: mutable darray[i64] = [-1 for _ in 0..<count], ranks: mutable darray[i64] = [0 for _ in 0..<(count * capacity)], graphs: mutable darray[i64] = [0]| -> graphs:
                if child == count:
                    raise CausalError.ResourceLimit if graphs[0] == max_graphs
                    graphs[0] += 1
                    for variable, size in degrees.enumerate() |graphs|:
                        graphs.push(size)
                        for index in 0..<size |graphs|:
                            graphs.push(parent_id(ranks[variable * capacity + index], variable))
                    child -= 1
                elif following(child, count, capacity, degrees[:], ranks[:]) can Abort.Panic:
                    if not (cycles(child, capacity, degrees[:], ranks[:], visited[:], pending[:]) can Abort.Panic):
                        child += 1
                        degrees[child] <- -1 if child < count
                else:
                    child -= 1

        # Intern the emitted parent lists into the family-ID representation
        # consumed by StructureLearning. No labeled graph objects are needed.
        def compile(domains: view[i64], most_parents: i64, max_graphs: i64, max_cells: i64) -> CompiledStructures error[CausalError] can[Memory.Allocate, Abort.Panic]:
            records: darray[i64] = try enumerate(domains.len.i64(), most_parents, max_graphs) can[Memory.Allocate, Abort.Panic]
            try interned(domains, records[0], records[1:], max_cells) can[Memory.Allocate, Abort.Panic]

        # Intern the parent lists of so many well-formed graphs: for each graph and variable how many parents, and which.
        def interned(domains: view[i64], graphs: i64, records: view[i64], max_cells: i64) -> CompiledStructures error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if domains.len == 0 or (any size in domains where size < 1 or size == 9223372036854775807)
            raise CausalError.ResourceLimit if max_cells < 1 or max_cells > 1152921504606846975
            cells, children, ends, parents, members =
                for _ in 0..<graphs |cells: mutable i64 = 0, children: mutable darray[i64] = [], ends: mutable darray[i64] = [], parents: mutable darray[i64] = [], members: mutable darray[i64] = [], cursor: mutable i64 = 0| -> (cells, children, ends, parents, members):
                    for child, cardinality in domains.enumerate() |cells, children, ends, parents, members, cursor|:
                        cursor <- |cells, children, ends, parents, members|
                            stop: i64 = cursor + 1 + records[cursor]
                            _ = |cells, children, ends, parents, members|
                                family: i64 =
                                    family_parents: view[i64] = records[cursor + 1:stop]
                                    found: i64 = existing(child, family_parents, children[:], ends[:], parents[:]) can Abort.Panic
                                    if found >= 0:
                                        found
                                    else:
                                        id: i64 = children.count.i64()
                                        cells <-
                                            size: i64 =
                                                for parent in family_parents |size: mutable i64 = cardinality + 1| -> size:
                                                    raise CausalError.ResourceLimit if size > (max_cells - cells) / domains[parent]
                                                    size *= domains[parent]
                                            raise CausalError.ResourceLimit if size > max_cells - cells
                                            cells + size
                                        children.push(child)
                                        for parent in family_parents |parents|:
                                            parents.push(parent)
                                        ends.push(parents.count.i64())
                                        id
                                members.push(family)
                            stop
            CompiledStructures{graphs: graphs, cells: cells, children: children, ends: ends, parents: parents, members: members}

        # Whether these are so many graphs without cycles over so many variables, in the form that `interned` reads.
        def well_formed(variables: i64, graphs: i64, records: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            stop =
                for _ in 0..<graphs |stop: i64 = 0| -> stop:
                    start: i64 = stop
                    for child in 0..<variables |stop|:
                        return false if stop >= records.len.i64() or records[stop] < 0 or records[stop] > records.len.i64() - stop - 1
                        return false if not (fit_parents(variables, child, records[stop + 1:stop + 1 + records[stop]]) can Abort.Panic)
                        stop <- stop + 1 + records[stop]
                    return false if not acyclic(variables, records[start:stop])
            stop == records.len.i64()

    private:
        def fit_parents(variables: i64, child: i64, parents: view[i64]) -> bool can[Abort.Panic]:
            for place, parent in parents.enumerate():
                return false if parent < 0 or parent >= variables or parent == child or (any earlier in parents[0:place] where earlier == parent)
            true

        # Settle the variables whose parents are all settled, until a round settles none.
        def acyclic(variables: i64, record: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            settled =
                for _ in 0..<variables |settled: darray[u8] = [0 for _ in 0..<variables]| -> settled:
                    changed =
                        for child in 0..<variables |settled, changed: bool = false, cursor: i64 = 0| -> changed:
                            changed <- |settled|
                                ready: bool = settled[child] == 0 and not (any parent in record[cursor + 1:cursor + 1 + record[cursor]] where settled[parent] == 0)
                                settled[child] <- 1 if ready else settled[child]
                                changed or ready
                            cursor <- cursor + 1 + record[cursor]
                    break if not changed
            not (any done in settled where done == 0)
