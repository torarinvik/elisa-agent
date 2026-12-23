"""
The C interface of asking while unsure: what an asking is worth, how sure to
be, and which sources to believe.

A record of askings is arrays the caller owns. Places are numbered from 0, an
option is one asking at one place, and a way is an option with a place it led
to. `options` holds each option's place and `ways` each way's option and later
place, both in the order first recorded. Chances fall in BANDS equal bands.
`counts` has BANDS × BANDS numbers a way and `answers` BANDS × 2 a place, all 0
to begin with. `asking_note` counts askings in one way's part of `counts`, from
the chance of the best answer before to that after, and `asking_judge` an
answer in one place's part of `answers`, with the share it was paid.

`asking_value` fills `cells`, `asking_cells` long, with what the record says
each option is worth. `charges` and `prices` are each option's, `middles` the
chance each band stands for, PULL how many answers' weight draws the judged
ones toward that, and SWEEPS how often at most askings that lead back are gone
through. `asking_offer` then names the place in `open` of the option worth
most, or -1, and `worths` receives its worth and what answering is had at. An
answer whose chance is no less is to be given, not the asking made. STATED is
CHANCE as it is read. A TOLD from 0 up takes an option over a plainer one only
where they lie that many standard errors apart.

`sureness_power` finds the power through which the chances of the answers held,
before and after each asking, do not drift, and `sureness_read` reads chances
through it. `sources_chances` turns what each source says of each answer into
chances, each source at its weight, and `sources_fit` learns the weights from
answers named as right: each of the names has the entries up to its `ends`,
an entry being a source's column and its words. `sources_weight` is the weight
of a source right with a stated chance.
"""
include "../../asking/sources.elisa.inc"
include "../../asking/sureness.elisa.inc"
include "../../asking/worth.elisa.inc"

module AskingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def asking(reason: AskingError) -> i32:
            match reason:
                AskingError.Shape: Shape
                AskingError.Setting: 45
                AskingError.Charge: 45

        def believing(reason: TrustError) -> i32:
            match reason:
                TrustError.Shape: Shape
                TrustError.Observation: 46

    public:
        def cells(bands: u64, places: u64, options: u64) -> u64:
            AskingWorth::cells_for(bands.usize(), places.usize(), options.usize()).u64()

        def note(table: mutable view[f64], bands: u64, before: view[f64], after: view[f64]) -> i32 can[Abort.Panic]:
            catch AskingWorth::note(table, bands.usize(), before, after):
                _: Success
                error reason: asking(reason)

        def judge(table: mutable view[f64], bands: u64, chance: f64, paid: f64) -> i32 can[Abort.Panic]:
            catch AskingWorth::judge(table, bands.usize(), chance, paid):
                _: Success
                error reason: asking(reason)

        def value(bands: u64, places: u64, options: view[i64], ways: view[i64], counts: view[f64], answers: view[f64], charges: view[f64], prices: view[f64], middles: view[f64], pull: f64, sweeps: u64, cells: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            record = AskingRecord{bands: bands.usize(), places: places.usize(), options: options, ways: ways, counts: counts, answers: answers}
            catch AskingWorth::value(record, AskingRule{charges: charges, prices: prices, middles: middles, pull: pull, sweeps: sweeps.usize()}, cells):
                _: Success
                error reason: asking(reason)

        def offer(bands: u64, places: u64, options: u64, pull: f64, cells: view[f64], answers: view[f64], place: u64, chance: f64, stated: f64, open: view[i64], told: f64, choice: mutable view[i64], worths: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if choice.len != 1 or worths.len != 2 or bands == 0
            valued = ValuedRecord{bands: bands.usize(), places: places.usize(), options: options.usize(), pull: pull, cells: cells, answers: answers}
            catch AskingWorth::offer(valued, place.usize(), chance, stated, open, told):
                taken:
                    choice[0] <- taken.choice
                    worths[0] <- taken.worth
                    catch AskingWorth::answer(valued, place.usize(), chance, stated):
                        had:
                            worths[1] <- had
                            Success
                        error reason:
                            asking(reason)
                error reason:
                    asking(reason)

        def power(before: view[f64], after: view[f64], errors: f64, output: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if output.len != 1
            catch Sureness::fitted_power(before, after, errors):
                found:
                    output[0] <- found
                    Success
                error reason:
                    asking(reason)

        def read(stated: view[f64], power: f64, output: mutable view[f64]) -> i32 can[Abort.Panic]:
            catch Sureness::read_all(stated, power, output):
                _: Success
                error reason: asking(reason)

        def chances(weights: view[f64], words: view[f64], output: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Sources::chances(weights, words, output):
                _: Success
                error reason: believing(reason)

        def fit(columns: view[i64], words: view[f64], ends: view[i64], named: view[i64], answers: u64, start: f64, pull: f64, most: u64, tolerance: f64, weights: mutable view[f64], steps: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if steps.len != 1
            catch Sources::fit(KeptNames{columns: columns, words: words, ends: ends, named: named}, answers.usize(), TrustPull{start: start, pull: pull, steps: most.i64(), tolerance: tolerance}, weights):
                taken:
                    steps[0] <- taken.u64()
                    Success
                error reason:
                    believing(reason)

        def weight(believed: f64, answers: u64) -> f64:
            Sources::weight_of(believed, answers.usize())

export fn elisa_agent_asking_cells(bands: u64, places: u64, options: u64) -> u64 = AskingInterface::cells
export fn elisa_agent_asking_note(table: mutable view[f64], bands: u64, before: view[f64], after: view[f64]) -> i32 = AskingInterface::note
export fn elisa_agent_asking_judge(table: mutable view[f64], bands: u64, chance: f64, paid: f64) -> i32 = AskingInterface::judge
export fn elisa_agent_asking_value(bands: u64, places: u64, options: view[i64], ways: view[i64], counts: view[f64], answers: view[f64], charges: view[f64], prices: view[f64], middles: view[f64], pull: f64, sweeps: u64, cells: mutable view[f64]) -> i32 = AskingInterface::value
export fn elisa_agent_asking_offer(bands: u64, places: u64, options: u64, pull: f64, cells: view[f64], answers: view[f64], place: u64, chance: f64, stated: f64, open: view[i64], told: f64, choice: mutable view[i64], worths: mutable view[f64]) -> i32 = AskingInterface::offer
export fn elisa_agent_sureness_power(before: view[f64], after: view[f64], errors: f64, power: mutable view[f64]) -> i32 = AskingInterface::power
export fn elisa_agent_sureness_read(stated: view[f64], power: f64, output: mutable view[f64]) -> i32 = AskingInterface::read
export fn elisa_agent_sources_chances(weights: view[f64], words: view[f64], chances: mutable view[f64]) -> i32 = AskingInterface::chances
export fn elisa_agent_sources_fit(columns: view[i64], words: view[f64], ends: view[i64], named: view[i64], answers: u64, start: f64, pull: f64, most: u64, tolerance: f64, weights: mutable view[f64], steps: mutable view[u64]) -> i32 = AskingInterface::fit
export fn elisa_agent_sources_weight(believed: f64, answers: u64) -> f64 = AskingInterface::weight
