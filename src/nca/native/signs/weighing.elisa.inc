"""
The belief in the ways of a case (THEORY §82.22).

An expert is believed by the product of its leading parts' beliefs, and that belief is shared among its ways by the
products of their other parts' beliefs, each over the number of values that the expert's ways holding the part give.
"""
include "./beliefs.elisa.inc"

module Weighing:
    private:
        # The product of the beliefs in a way's other parts, each over its number of values; `sure` is believed wholly.
        def rest(cases: SignCases&, way: i64, table: view[f64], sure: i64) -> f64 can[Abort.Panic]:
            row: view[i64] = Rows::row(&cases.rests, way)
            for place in 0..<row.len / 2 |share: f64 = 1.0| -> share:
                share <- share * ((1.0 if row[2 * place] == sure else table[row[2 * place]]) / row[2 * place + 1].f64())

        def holds(cases: SignCases&, way: i64, part: i64) -> bool can[Abort.Panic]:
            row: view[i64] = Rows::row(&cases.rests, way)
            any place in 0..<row.len / 2 where row[2 * place] == part

        # The product of the beliefs in some parts.
        def product(parts: view[i64], table: view[f64]) -> f64 can[Abort.Panic]:
            for part in parts |belief: f64 = 1.0| -> belief:
                belief <- belief * table[part]

        # Shares an expert's belief among its ways, the first way of the case being `first`.
        def share_expert(cases: SignCases&, expert: i64, first: i64, table: view[f64], weights: mutable darray[f64]&) -> void can[Memory.Allocate, Abort.Panic]:
            each: darray[f64] = [rest(cases, way, table, -1) for way in Rows::row(&cases.members, expert)]
            scale: f64 =
                whole: f64 = Sums::compensated(each[:])
                product(Rows::row(&cases.leading, expert), table) / whole if whole > 0.0 else 0.0
            for place, way in Rows::row(&cases.members, expert).enumerate() |weights|:
                weights[way - first] <- scale * each[place]

    public:
        # Writes the belief in each way of a case, by its place there: 0 for one that gives no value, and with `kept` for
        # one whose expert has no right way.
        def weigh(cases: SignCases&, case: i64, table: view[f64], kept: bool, weights: mutable darray[f64]&) -> void can[Memory.Allocate, Abort.Panic]:
            Dense::fill(weights, (cases.ends[case] - SignCase::start(cases, case)).usize(), 0.0)
            for expert in SignCase::first_expert(cases, case)..<cases.expert_ends[case] |weights|:
                share_expert(cases, expert, SignCase::start(cases, case), table, weights) if not kept or cases.kept[expert]

        def weights(cases: SignCases&, case: i64, table: view[f64], kept: bool) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            weights: mutable darray[f64] = []
            _ = |weights|
                weigh(cases, case, table, kept, &weights)
            weights[:].clone()

        # The sum of the beliefs in a case's right ways.
        def on_right(cases: SignCases&, case: i64, weights: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            right: darray[f64] = [weight for place, weight in weights.enumerate() if cases.right[SignCase::start(cases, case) + place.i64()]]
            Sums::compensated(right[:])

        # The belief in a way by itself.
        def alone(cases: SignCases&, way: i64, table: view[f64]) -> f64 can[Abort.Panic]:
            product(Rows::row(&cases.ways, way), table)

        # What a way would be believed were one of its other parts sure, which that part's own belief does not enter
        # (NCA.sure_part_share_free_of_its_belief).
        def sure(cases: SignCases&, way: i64, part: i64, table: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            scale: f64 =
                whole: f64 =
                    each: darray[f64] = [rest(cases, one, table, part) for one in Rows::row(&cases.members, cases.experts[way]) if holds(cases, one, part)]
                    Sums::compensated(each[:])
                product(Rows::row(&cases.leading, cases.experts[way]), table) / whole if whole > 0.0 else 0.0
            scale * rest(cases, way, table, part)
