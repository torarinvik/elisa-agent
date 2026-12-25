"""
The records that a store's cases were retained from, by the records' names. One record may be a case of several routes.
"""
include "../memory/keys.elisa.inc"

struct CaseNames:
    keys: mutable KeyTable
    # Each name's newest case.
    newest: mutable darray[i64]
    # For each case the number of its name, or -1, and the case of that name before it, or -1.
    names: mutable darray[i64]
    earlier: mutable darray[i64]

# Names one after another, and where each ends.
struct RecordNames:
    data: view[u8]
    ends: view[i64]

module CaseNaming:
    public:
        def fits(names: RecordNames) -> bool can[Abort.Panic]:
            for stop in names.ends |first: i64 = 0| -> first == names.data.len.i64():
                return false if stop < first
                first <- stop

        def at(names: RecordNames, place: usize) -> view[u8] can[Abort.Panic]:
            names.data[(names.ends[place - 1] if place != 0 else 0):names.ends[place]]

        def empty() -> CaseNames can[Memory.Allocate]:
            CaseNames{keys: KeyTables::empty(), newest: [], names: [], earlier: []}

        # Name a case. Cases are named in their order, and one that was passed over has no name.
        def noted(table: mutable CaseNames&, case: i64, name: view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            requires case >= table.names.count.i64()
            table.earlier.extend([-1 for _ in table.names.count.i64()..<case])
            table.names.extend([-1 for _ in table.names.count.i64()..<case])
            number: i64 = |table|
                known: i64 = KeyTables::number(&table.keys, 0, name)
                known if known >= 0 else entered(table, name)
            table.names.push(number)
            table.earlier.push(table.newest[number])
            table.newest[number] <- case

        # The newest case of a name, or -1. `earlier` leads to the others.
        def newest(table: CaseNames&, name: view[u8]) -> i64 can[Abort.Panic]:
            number: i64 = KeyTables::number(&table.keys, 0, name)
            -1 if number < 0 else table.newest[number]

        # The case of a name that belongs to a route, or -1.
        def of_route(table: CaseNames&, owners: view[i64], route: i64, name: view[u8]) -> i64 can[Abort.Panic]:
            case: mutable i64 = newest(table, name)
            while case >= 0 and owners[case] != route |case|:
                case <- table.earlier[case]
            case

        def is_named(table: CaseNames&, case: i64) -> bool can[Abort.Panic]:
            case >= 0 and case < table.names.count.i64() and table.names[case] >= 0

        def name(table: CaseNames&, case: i64) -> view[u8] can[Abort.Panic]:
            requires is_named(table, case)
            KeyTables::key(&table.keys, table.names[case])

    private:
        def entered(table: mutable CaseNames&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            table.newest.push(-1)
            KeyTables::added(&table.keys, 0, name)
