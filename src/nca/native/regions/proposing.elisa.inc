"""
Proposing experts for the regions of the cases in which the expert in use is wrong (THEORY §36.26, §36.31 to §36.33).

A feature of the caller divides the cases into regions. For those with the most errors the caller proposes experts, and may
refine the best of a region while it is wrong on some of its cases. Each expert is offered alone in its region, and then
experts for several regions together, those that serve the most cases first.
"""
include "std:collections.elisa"
include "./choices.elisa.inc"

error RegionError:
    # Numbers do not fit together, or a limit is negative.
    Malformed
    # The caller could not go on.
    Stopped
    # A proposed expert takes or gives something else than the one in use.
    Foreign
    # What an expert costs is not finite and nonnegative.
    Costly

# Experts have numbers: 0 is in use, and those proposed follow in their order. An answer below 0 stops.
effect RegionCaller:
    # The number of the region of a case, below the number of cases.
    def region(row: i64) -> i64

    # Whether an expert is right on a case, 1 or 0.
    def right(expert: i64, row: i64) -> i64

    # Proposes experts for some cases, or some that go on from an expert, and says how many were proposed in all.
    def propose(rows: view[i64]) -> i64
    def refine(expert: i64, rows: view[i64]) -> i64

    # What an expert costs. The answer is 1, 0 if it is the one in use itself, and 2 if it cannot stand in for that.
    def describe(expert: i64, cost: mutable f64&) -> i64

struct RegionLimits:
    regions: i64
    combinations: i64
    refinements: i64

struct RegionExpert:
    cost: f64
    # Whether it is another than the one in use.
    other: bool
    # The expert that it goes on from, or 0.
    seed: i64
    # On how many cases of its region it is right, or -1 where that was not counted.
    served: mutable i64

# A region with errors, and which experts were proposed for it.
struct ErrorRegion:
    number: i64
    errors: mutable i64
    # Its place among the regions in the order of their first cases.
    place: i64
    size: mutable i64
    first: i64
    last: i64

struct RegionOffers:
    # Each offer as pairs of a region and an expert.
    offers: mutable NumberRows
    experts: mutable darray[RegionExpert]
    refinements: mutable i64

module RegionProposals:
    private:
        def told(answer: i64) -> i64 error[RegionError]:
            raise RegionError.Stopped if answer < 0
            answer

        def more_errors(left: ErrorRegion, right: ErrorRegion) -> bool:
            left.errors > right.errors or (left.errors == right.errors and left.place < right.place)

        # Asks for the region of each case and whether the expert in use is wrong there.
        def ask(regions: mutable view[i64], wrong: mutable view[bool]) -> void error[RegionError] can[RegionCaller, Abort.Panic]:
            for row in 0..<regions.len |regions, wrong|:
                regions[row] <- try told(RegionCaller.region(row.i64()))
                raise RegionError.Malformed if regions[row] >= regions.len.i64()
                right: i64 = try told(RegionCaller.right(0, row.i64()))
                wrong[row] <- right == 0

        # The regions of the cases, and how many errors each has.
        def counted(regions: view[i64], wrong: view[bool]) -> darray[ErrorRegion] can[Memory.Allocate, Abort.Panic]:
            for row, number in regions.enumerate() |met: darray[ErrorRegion] = [], places: darray[i64] = [-1 for _ in regions]| -> met:
                if places[number] < 0:
                    places[number] <- met.count.i64()
                    met.push(ErrorRegion{number: number, errors: 0, place: met.count.i64(), size: 0, first: 0, last: 0})
                met[places[number]].size <- met[places[number]].size + 1
                met[places[number]].errors <- met[places[number]].errors + (1 if wrong[row] else 0)

        # Those with errors, the most first.
        def by_errors(met: view[ErrorRegion]) -> darray[ErrorRegion] can[Memory.Allocate, Abort.Panic]:
            wrong: mutable darray[ErrorRegion] = [region for region in met if region.errors > 0]
            sort[ErrorRegion](wrong, more_errors)
            wrong

        def described(expert: i64, seed: i64) -> RegionExpert error[RegionError] can[RegionCaller, Abort.Panic]:
            cost: mutable f64 = 0.0
            answer: i64 = try told(RegionCaller.describe(expert, &cost))
            raise RegionError.Foreign if answer > 1
            raise RegionError.Costly if not (cost >= 0.0 and cost - cost == 0.0)
            RegionExpert{cost: cost, other: answer == 1, seed: seed, served: -1}

        # Offers the experts that were proposed since for a region, each alone.
        def noted(state: mutable RegionOffers&, region: i64, count: i64, seed: i64) -> void error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            raise RegionError.Malformed if count < state.experts.count.i64() - 1
            for expert in state.experts.count.i64()..<count + 1 |state|:
                state.experts.push(try described(expert, seed))
                offer: i64[2] = [region, expert]
                Rows::add(&state.offers, offer[:])

        # On how many cases of its region an expert is right, which is asked once.
        def served(state: mutable RegionOffers&, expert: i64, rows: view[i64]) -> i64 error[RegionError] can[RegionCaller, Abort.Panic]:
            if state.experts[expert].served < 0:
                state.experts[expert].served <-
                    for row in rows |count: i64 = 0| -> count:
                        count <- count + (1 if (try told(RegionCaller.right(expert, row))) != 0 else 0)
            state.experts[expert].served

        # The expert that serves the most cases of a region, of equals the one that costs least and then the first. The one in
        # use is right on `standing`.
        def best(state: mutable RegionOffers&, rows: view[i64], standing: i64, first: i64) -> i64 error[RegionError] can[RegionCaller, Abort.Panic]:
            state.experts[0].served <- standing
            for expert in first..<state.experts.count.i64() |state, chosen: i64 = 0| -> chosen:
                continue if not state.experts[expert].other
                right: i64 = try served(state, expert, rows)
                if right > state.experts[chosen].served or (right == state.experts[chosen].served and state.experts[expert].cost < state.experts[chosen].cost):
                    chosen <- expert

        # Has experts proposed for a region, and the best refined where that is not right on every case.
        def trained(state: mutable RegionOffers&, region: ErrorRegion, rows: view[i64], refinements: i64) -> ErrorRegion error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            first: i64 = state.experts.count.i64()
            _ = |state|
                proposed: i64 = try told(RegionCaller.propose(rows))
                try noted(state, region.number, proposed, 0)
            if state.refinements < refinements:
                seed: i64 = try best(state, rows, region.size - region.errors, first)
                if state.experts[seed].served < region.size:
                    state.refinements <- state.refinements + 1
                    refined: i64 = try told(RegionCaller.refine(seed, rows))
                    try noted(state, region.number, refined, seed)
            ErrorRegion{number: region.number, errors: region.errors, place: region.place, size: region.size, first: first, last: state.experts.count.i64()}

        # An entry of a family: an expert, or 0 to leave the region to the one in use.
        struct RegionChoice:
            expert: i64
            served: i64
            cost: f64

        def better(left: RegionChoice, right: RegionChoice) -> bool:
            return left.served > right.served if left.served != right.served
            left.cost < right.cost or (left.cost == right.cost and left.expert < right.expert)

        # What may be chosen for a region, the best first.
        def family(state: mutable RegionOffers&, region: ErrorRegion, rows: view[i64]) -> darray[RegionChoice] error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            choices: mutable darray[RegionChoice] =
                for expert in region.first..<region.last |state, choices: darray[RegionChoice] = [RegionChoice{expert: 0, served: region.size - region.errors, cost: 0.0}]| -> choices:
                    continue if not state.experts[expert].other
                    choices.push(RegionChoice{expert: expert, served: try served(state, expert, rows), cost: state.experts[expert].cost})
            sort[RegionChoice](choices, better)
            choices

        # The pairs of an offer for the regions that a choice does not leave to the expert in use.
        def paired(families: Families&, choices: view[RegionChoice], regions: view[ErrorRegion], places: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for axis, place in places.enumerate() |pairs: darray[i64] = []| -> pairs:
                expert: i64 = choices[(families.ends[axis - 1] if axis > 0 else 0) + place].expert
                if expert > 0:
                    pairs.push(regions[axis].number)
                    pairs.push(expert)

        # Offers experts for several regions together, `most` such offers.
        def combine(state: mutable RegionOffers&, regions: view[ErrorRegion], cases: view[i64], most: i64) -> void error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            choices, ends =
                for region in regions |state, choices: darray[RegionChoice] = [], ends: darray[i64] = []| -> (choices, ends):
                    choices.extend((try family(state, region, rows_of(cases, region.number)[:]))[:])
                    ends.push(choices.count.i64())
            families: Families = Families{entries: [FamilyEntry{served: choice.served, cost: choice.cost} for choice in choices], ends: ends}
            # The choices with no expert and with one alone are not offered again.
            passed: i64 = 1 + choices.count.i64() - regions.len.i64()
            search: mutable ChoiceSearch = Choices::begun(&families)
            for _ in 0..<most + passed |state, search, offered: i64 = 0|:
                pairs: darray[i64] =
                    places: darray[i64] = Choices::next(&search, &families)
                    break if places.count == 0 or offered == most
                    paired(&families, choices[:], regions, places[:])
                if pairs.count >= 4:
                    offered <- offered + 1
                    Rows::add(&state.offers, pairs[:])

        def rows_of(cases: view[i64], region: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [row.i64() for row, number in cases.enumerate() if number == region]

        def offered(state: mutable RegionOffers, cases: i64, limits: RegionLimits&) -> RegionOffers error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            _ = |state|
                regions: mutable darray[i64] = [0 for _ in 0..<cases]
                wrong: mutable darray[bool] = [false for _ in 0..<cases]
                try ask(regions[:], wrong[:])
                try serve(&state, regions[:], wrong[:], limits)
            state

    public:
        def nothing() -> RegionOffers can[Memory.Allocate]:
            RegionOffers{offers: Rows::empty(), experts: [RegionExpert{cost: 0.0, other: false, seed: 0, served: 0}], refinements: 0}

        # Whether limits can be kept.
        def sensible(limits: RegionLimits&) -> bool:
            limits.regions > 0 and limits.combinations >= 0 and limits.refinements >= 0

        # Adds the offers for cases whose regions are known, and whether the expert in use is wrong there.
        def serve(state: mutable RegionOffers&, regions: view[i64], wrong: view[bool], limits: RegionLimits&) -> void error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            requires regions.len == wrong.len
            state.refinements <- 0
            served: darray[ErrorRegion] = |state|
                worst: darray[ErrorRegion] = by_errors(counted(regions, wrong)[:])
                if limits.refinements > 0 and worst.count > 0:
                    state.experts[0] <- try described(0, 0)
                for region in worst[0:(limits.regions if limits.regions < worst.count.i64() else worst.count.i64())] |state, served: darray[ErrorRegion] = []| -> served:
                    after: ErrorRegion = try trained(state, region, rows_of(regions, region.number)[:], limits.refinements)
                    served.push(after) if after.last > after.first
            if served.count > 1 and limits.combinations > 0:
                try combine(state, served[:], regions, limits.combinations)

        # The offers for so many cases.
        def proposed(cases: i64, limits: RegionLimits&) -> RegionOffers error[RegionError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            raise RegionError.Malformed if cases < 1 or not sensible(limits)
            try offered(nothing(), cases, limits)
