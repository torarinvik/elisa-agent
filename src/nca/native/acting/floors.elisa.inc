"""
Choosing among actions that change what several entities have, each of which has a floor (THEORY §90.4, §90.5). An action
counts by the total of the levels it leaves and by its shortfall: how far, in all, it leaves entities below their floors.
"""
include "estimation/exact_sum.elisa"

struct FlooredActions:
    totals: mutable darray[f64]
    shortfalls: mutable darray[f64]

module Floors:
    private:
        # The place of a choice of the least shortfall and then of the greatest total, the first of those that tie.
        def better(actions: FlooredActions&, place: usize, best: usize) -> bool can[Abort.Panic]:
            actions.shortfalls[place] < actions.shortfalls[best] or (actions.shortfalls[place] == actions.shortfalls[best] and actions.totals[place] > actions.totals[best])

    public:
        # How far levels fall below the floors in all, not counting falls within the slack.
        def shortfall(levels: view[f64], floors: view[f64], slack: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires levels.len == floors.len
            missed: darray[f64] = [floors[place] - levels[place] for place in 0..<floors.len if floors[place] - levels[place] > slack]
            ExactSum::of(missed[:])

        # The action of greatest total among those that keep every floor or, where none does, the one of least shortfall
        # and then of greatest total.
        def chosen(actions: FlooredActions&) -> usize can[Abort.Panic]:
            requires actions.totals.count > 0 and actions.totals.count == actions.shortfalls.count
            for place in 1..<actions.totals.count |best: usize = 0| -> best:
                best <- place if better(actions, place, best) else best

        # The price of a unit of shortfall above which the total less what it costs chooses as the floors do, where an
        # action keeps every floor: the spread of the totals over the least shortfall there is.
        def least_price(actions: FlooredActions&) -> f64 can[Abort.Panic]:
            requires actions.totals.count > 0 and actions.totals.count == actions.shortfalls.count
            low, high =
                for total in actions.totals |low: f64 = actions.totals[0], high: f64 = actions.totals[0]| -> (low, high):
                    low <- total if total < low else low
                    high <- total if total > high else high
            least: f64 =
                for short in actions.shortfalls |least: f64 = 0.0| -> least:
                    least <- short if short > 0.0 and (least == 0.0 or short < least) else least
            (high - low) / least if least > 0.0 else 0.0
