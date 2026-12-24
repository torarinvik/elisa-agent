"""
A plan that the planner found, as the columns that a run reads (`PlanRuns`). Types keep the planner's numbers. The nodes and the
experts are numbered anew, each node after those it is made of.
"""
include "../planner/resolving.elisa.inc"
include "./executing.elisa.inc"

struct PlanProgram:
    nodes: mutable darray[i64]
    links: darray[i64]
    # The rule of each expert.
    rules: darray[i64]
    root: i64

module PlanPrograms:
    private:
        # What was read of a plan so far: the place of each node and of each rule, by the planner's numbers.
        struct ProgramReading:
            nodes: mutable darray[i64]
            links: mutable darray[i64]
            rules: mutable darray[i64]
            places: mutable NumberMap
            experts: mutable NumberMap

        def output_of(reading: ProgramReading&, place: i64) -> i64 can[Abort.Panic]:
            reading.nodes[6 * place + 1]

        def expert_of(reading: mutable ProgramReading&, rule: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&reading.experts, rule):
                NumberMaps::put(&reading.experts, rule, reading.rules.count.i64())
                reading.rules.push(rule)
            NumberMaps::found(&reading.experts, rule, -1)

        # Adds a node of this kind, output and detail, made of these.
        def added(reading: mutable ProgramReading&, row: i64[3], arguments: view[i64], slots: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            first: i64 = reading.links.count.i64()
            for part in arguments |reading|:
                reading.links.push(NumberMaps::found(&reading.places, part, -1))
            for part in slots |reading|:
                reading.links.push(NumberMaps::found(&reading.places, part, -1))
            reading.nodes.extend(row[:])
            reading.nodes.extend([first, arguments.len.i64(), slots.len.i64()][:])

        def read(state: mutable PlannerState&, reading: mutable ProgramReading&, node: i64) -> void can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = WordTables::entry(&state.search.plans.nodes, node).clone()
            if words[0] == Planner::Given:
                added(reading, [0, words[1], words[2]], words[0:0], words[0:0])
            elif words[0] == Planner::Mapped:
                # The planner names a map's body before its source.
                parts: i64[2] = [words[3], words[2]]
                body: i64 = output_of(reading, NumberMaps::found(&reading.places, words[2], -1))
                added(reading, [1, TypeTerms::sequence_of(&state.search.tables.types, body), words[1]], parts[:], words[0:0])
            else:
                applied(state, reading, words[:])

        def applied(state: mutable PlannerState&, reading: mutable ProgramReading&, words: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            rule: i64 = words[0]
            inputs: i64 = Rows::size(&state.rules.inputs, rule)
            first, stop = Rules::slots_of(&state.rules, rule)
            output: i64 = TypeTerms::substituted(&state.search.tables.types, state.rules.outputs[rule], words[1 + inputs + stop - first:])
            added(reading, [2, output, expert_of(reading, rule)], words[1:1 + inputs], words[1 + inputs:1 + inputs + stop - first])

    public:
        # The program of the plan with this number.
        def of(state: mutable PlannerState&, plan: i64) -> PlanProgram can[Memory.Allocate, Abort.Panic]:
            requires plan >= 0
            wanted: i64[1] = [plan]
            parts: darray[i64] = PlanNodes::parts(&state.rules, &state.search.plans, wanted[:])
            reading: mutable ProgramReading = ProgramReading{nodes: [], links: [], rules: [], places: NumberMaps::empty(), experts: NumberMaps::empty()}
            _ = |state, reading|
                for place, node in parts.enumerate() |state, reading|:
                    read(state, &reading, node)
                    NumberMaps::put(&reading.places, node, place.i64())
            PlanProgram{nodes: reading.nodes, links: reading.links, rules: reading.rules, root: parts.count.i64() - 1}
