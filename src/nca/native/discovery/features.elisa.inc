"""
What features say of labelled cases, as numbers: a column for each feature, equal answers alike within it.

A feature may be known for all cases or only for those of one node of a tree, where it was proposed.
"""
include "../planner/rows.elisa.inc"
include "../planning_parts/word_table.elisa.inc"
include "../credit/sums.elisa.inc"

error TreeError:
    # Numbers do not fit together, a limit is not positive or a cost is negative or not finite.
    Malformed
    # The caller could not go on.
    Stopped
    # The splits to be looked at follow on more of each other than can be gone through.
    Deep

effect FeatureCaller:
    # What a feature says of a case, a number from 0 below that of all cases, or less than 0 to stop.
    def value(feature: i64, case: i64) -> i64

    # Proposes more features for these cases. How many there are now in all, or less than 0 to stop.
    def propose(cases: view[i64]) -> i64

    # What it costs to ask a feature once.
    def cost(feature: i64) -> f64

struct FeatureColumns:
    # Column f begins at `starts[f]` and is of the cases of the node `nodes[f]`.
    cells: mutable darray[i64]
    starts: mutable darray[i64]
    nodes: mutable darray[i64]
    costs: mutable darray[f64]

module Columns:
    private:
        # The place of a case among cases that ascend.
        def place_of(cases: view[i64], case: i64) -> i64 can[Abort.Panic]:
            while low < high |low: i64 = 0, high: i64 = cases.len.i64()| -> low:
                middle: i64 = low + (high - low) / 2
                if cases[middle] < case:
                    low <- middle + 1
                else:
                    high <- middle

        def asked_cost(feature: i64) -> f64 error[TreeError] can[FeatureCaller]:
            cost: f64 = FeatureCaller.cost(feature)
            raise TreeError.Malformed if not (cost >= 0.0 and cost - cost == 0.0)
            cost

    public:
        def empty() -> FeatureColumns can[Memory.Allocate]:
            FeatureColumns{cells: [], starts: [], nodes: [], costs: []}

        def count(columns: FeatureColumns&) -> i64:
            columns.starts.count.i64()

        # Asks the next feature about the cases of a node. Node 0 has all cases.
        def ask(columns: mutable FeatureColumns&, node: i64, cases: view[i64], every: i64) -> void error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            columns.costs.push(try asked_cost(count(columns)))
            columns.nodes.push(node)
            columns.starts.push(columns.cells.count.i64())
            for case in cases |columns|:
                value: i64 = FeatureCaller.value(count(columns) - 1, case)
                raise TreeError.Stopped if value < 0
                raise TreeError.Malformed if value >= every
                columns.cells.push(value)

        # Where in its column a feature says something of a case. `cases` are those of the feature's node.
        def place(columns: FeatureColumns&, feature: i64, cases: view[i64], case: i64) -> i64 can[Abort.Panic]:
            requires feature >= 0
            case if columns.nodes[feature] == 0 else place_of(cases, case)

        def cell(columns: FeatureColumns&, feature: i64, cases: view[i64], case: i64) -> i64 can[Abort.Panic]:
            requires feature >= 0
            columns.cells[columns.starts[feature] + place(columns, feature, cases, case)]
