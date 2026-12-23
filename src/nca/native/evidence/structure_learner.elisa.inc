# Structures weighed by the rows seen, for callers in other languages, who hold them between calls.
include "../public/beliefs/causal_structures.elisa"

struct StructureLearner:
    memory: owned region
    state: mutable CausalStructures @memory

module StructureLearners:
    public:
        def generated(domains: view[i64], most_parents: i64, max_graphs: i64, max_cells: i64, sample_size: f64) -> StructureLearner error[CausalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            StructureLearner{memory: move memory, state: try StructureBooks::generated(domains, most_parents, StructureLimits{graphs: max_graphs, cells: max_cells}, sample_size)}

        def among(domains: view[i64], graphs: view[i64], logs: view[f64], max_cells: i64, sample_size: f64) -> StructureLearner error[CausalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            StructureLearner{memory: move memory, state: try StructureBooks::among(domains, graphs, logs, max_cells, sample_size)}

        def saved(model: StructureLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            StructureImages::saved(&model.state)

        def opened(image: view[u8]) -> StructureLearner error[CausalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            StructureLearner{memory: move memory, state: try StructureImages::opened(image)}

        def recalled(model: mutable StructureLearner&, child: i64, parents: view[i64], values: view[i64], value: i64, count: i64) -> void error[CausalError] can[Abort.Panic]:
            try StructureBooks::recalled(&model.state, child, parents, values, value, count)

        def count(model: StructureLearner&) -> i64:
            model.state.table.graphs

        def updated(model: mutable StructureLearner&, rows: view[i64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            try StructureBooks::observed(&model.state, rows)
            StructureBooks::weights(&model.state)

        def observe(model: mutable StructureLearner&, rows: view[i64]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            try StructureBooks::observed(&model.state, rows)

        def observe_flagged(model: mutable StructureLearner&, rows: view[i64], flags: view[u8]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            try StructureBooks::observed_flagged(&model.state, rows, flags)

        def posterior(model: StructureLearner&) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            StructureBooks::weights(&model.state)

        def information(model: StructureLearner&, settings: view[i64], max_outcomes: i64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            StructureBooks::telling(&model.state, settings, max_outcomes)
