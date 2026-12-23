# The causal structures over some variables with at most so many parents each, weighed by the rows seen (THEORY §91.2).
# A learner owns its tables, its counts and its log weights between calls.
include "../causal.elisa.inc"
include "../structure_learning.elisa.inc"
include "../causal_graphs.elisa.inc"

struct StructureLearner:
    memory: owned region
    state: mutable StructureState @memory

module StructureLearners:
    public:
        def generated(domains: view[i64], most_parents: i64, max_graphs: i64, max_cells: i64, sample_size: f64) -> StructureLearner error[CausalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            StructureLearner{memory: move memory, state: try CausalGraphs::initialize(domains, most_parents, max_graphs, max_cells, sample_size)}

        def count(model: StructureLearner&) -> i64:
            model.state.table.graphs

        def variables(model: StructureLearner&) -> usize:
            model.state.domains.count

        def updated(model: mutable StructureLearner&, rows: view[i64]) -> darray[f64] error[CausalError] can[StructureLearning::ObservationInput, Memory.Allocate, Abort.Panic]:
            StructureLearning::learn(model.state.domains[:], model.state.table.children[:], model.state.table.ends[:], model.state.table.parents[:], model.state.table.members[:], rows, model.state.sample_size, model.state.counts[:], model.state.weights[:])

        def observe(model: mutable StructureLearner&, rows: view[i64]) -> void error[CausalError] can[StructureLearning::ObservationInput, Memory.Allocate, Abort.Panic]:
            try StructureLearning::observe(model.state.domains[:], model.state.table.children[:], model.state.table.ends[:], model.state.table.parents[:], model.state.table.members[:], rows, model.state.sample_size, model.state.counts[:], model.state.weights[:])

        def observe_flagged(model: mutable StructureLearner&, rows: view[i64], flags: view[u8]) -> void error[CausalError] can[StructureLearning::ObservationInput, Memory.Allocate, Abort.Panic]:
            try StructureLearning::observe_flagged(model.state.domains[:], model.state.table.children[:], model.state.table.ends[:], model.state.table.parents[:], model.state.table.members[:], rows, flags, model.state.sample_size, model.state.counts[:], model.state.weights[:])

        def posterior(model: StructureLearner&) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            StructureLearning::posterior(model.state.weights[:])

        def information(model: StructureLearner&, settings: view[i64], max_outcomes: i64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            StructureLearning::telling(model.state.domains[:], model.state.table.children[:], model.state.table.ends[:], model.state.table.parents[:], model.state.table.members[:], settings, model.state.sample_size, model.state.counts[:], model.state.weights[:], max_outcomes)
