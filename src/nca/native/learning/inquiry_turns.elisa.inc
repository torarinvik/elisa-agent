"""
How an inquiring learner joins actions under turns, finds which turns leave their judgements as
they are, and tells such images of a situation apart (THEORY §54.8 and §54.10).
"""
include "./inquiry_state.elisa.inc"

# The probes read for an action, `width` for each of its alike images: first the ones that tell the
# images apart, then the view.
struct InquiryImages:
    order: darray[i64]
    width: usize
    count: usize

module InquiryTurns:
    private:
        # The judgements from `first` on, each through its action's turn.
        def through_turns(state: InquiryState&, first: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            aligned: mutable darray[i64] = [0 for _ in state.rows.codes[first * state.settings.probes:]]
            _ = |aligned|
                chosen: darray[i64] = [state.actions.frames[2 * action.usize() + 1] for action in state.rows.actions[first:]]
                TurnAlignment::apply(state.rows.codes[first * state.settings.probes:], state.settings.probes, state.turns[:], chosen[:], aligned[:])
            aligned

        def likened(state: InquiryState&, number: usize) -> bool can[Abort.Panic]:
            turns: usize = InquiryParts::turn_count(state)
            any alike in state.actions.same[number * turns:(number + 1) * turns] where alike != 0

        # The turns under which an action's judgements are alike, the identity first.
        def images_of(state: InquiryState&, number: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            turns: usize = InquiryParts::turn_count(state)
            [place for turn in 0..<turns if turn == 0 or state.actions.same[number * turns + turn] != 0 for place in state.turns[turn * state.settings.probes:(turn + 1) * state.settings.probes]]

        # Turned rows, each in the image that reads first.
        def imaged(state: InquiryState&, codes: view[i64], kinds: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            turns, offsets =
                for number in 0..<state.actions.names.count |turns: darray[i64] = [], offsets: darray[i64] = [0]| -> (turns, offsets):
                    turns.extend(images_of(state, number)[:]) if likened(state, number)
                    offsets.push(turns.count.i64())
            result: mutable darray[i64] = [0 for _ in codes]
            FirstImages::project(codes, state.settings.probes, kinds, turns[:], offsets[:], state.actions.pivots[:], state.view[:], result[:], true)
            result

        # What is read for an action under each of `turns`, all through its own turn.
        def images_through(state: InquiryState&, number: i64, turns: view[i64]) -> InquiryImages can[Memory.Allocate, Abort.Panic]:
            ordered, width = FirstImages::ordered(turns, state.settings.probes, state.view[:], state.actions.pivots[InquiryParts::kind_of(state, number)])
            order: darray[i64] =
                turn: usize = state.actions.frames[2 * number.usize() + 1].usize()
                [state.turns[turn * state.settings.probes + probe.usize()] for probe in ordered]
            InquiryImages{order: order, width: width, count: ordered.count / width if width > 0 else 1}

        def any_likened(state: InquiryState&) -> bool can[Abort.Panic]:
            any alike in state.actions.same where alike != 0

        def replaced[T](column: mutable darray[T]&, start: usize, values: view[T]) -> bool can[Abort.Panic]:
            for place, value in values.enumerate() |column, changed: bool = false| -> changed:
                changed <- changed or column[start + place] != value
                column[start + place] <- value

        # Let each action join an earlier one under the turn that explains the two most cheaply
        # together. Whether any join changed.
        def joined(state: mutable InquiryState&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if state.actions.names.count < 2
            frames: mutable darray[i64] = [0 for _ in state.actions.frames]
            _ = |frames|
                table: InquiryTable = InquiryParts::table(state, state.rows.codes[:], state.rows.actions[:])
                TurnAlignment::aligned(InquiryParts::aligned(table, state.turns[:]), state.settings.ways.alike or state.settings.ways.steady, state.settings.price, state.actions.frames[:], frames[:])
            replaced(&state.actions.frames, 0, frames[:])

        # Which turns leave the judgements of `chosen`, or of every action where it is -1, as they are.
        # Whether any did or no longer does.
        def resembled(state: mutable InquiryState&, judged: TurnAlignment::AlignedJudgements&, chosen: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            turns: usize = InquiryParts::turn_count(state)
            for number in 0..<state.actions.names.count |state, changed: bool = false| -> changed:
                continue if chosen >= 0 and number.i64() != chosen
                found: mutable darray[u8] = [0.u8() for _ in 0..<turns]
                if InquiryParts::kind_of(state, number.i64()) == number.i64():
                    TurnAlignment::likeness(judged, number.i64(), state.settings.price, found[:])
                changed <- replaced(&state.actions.same, number * turns, found[:]) or changed

        # The probe that tells the images of an action's judgements apart most cheaply, or -1.
        def pivot_of(state: InquiryState&, judged: TurnAlignment::AlignedJudgements&, number: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if not likened(state, number)
            codes, good =
                rows: darray[usize] = [row for row, kind in judged.actions.enumerate() if kind == number.i64()]
                ([code for row in rows for code in judged.raw[row * judged.probes:(row + 1) * judged.probes]], [judged.good[row] for row in rows])
            images: darray[i64] = images_of(state, number)
            imaging: TurnAlignment::Imaging = TurnAlignment::Imaging{codes: codes[:], probes: judged.probes, good: good[:], images: images[:], view_probes: state.view[:], values: judged.values}
            candidates: darray[i64] = ([probe.i64() for probe in 0..<judged.probes] if state.settings.shortlist < 0 else TurnAlignment::ranked(imaging, state.settings.price, state.settings.shortlist.usize()))
            TurnAlignment::pivot(imaging, candidates[:], state.actions.pivots[number], state.settings.price)

        def pivoted(state: mutable InquiryState&, judged: TurnAlignment::AlignedJudgements&, chosen: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            for number in 0..<state.actions.names.count |state, changed: bool = false| -> changed:
                continue if chosen >= 0 and number.i64() != chosen
                pivot: i64 = pivot_of(state, judged, number)
                changed <- changed or pivot != state.actions.pivots[number]
                state.actions.pivots[number] <- pivot

        def joined_table(state: InquiryState&) -> InquiryTable can[Memory.Allocate, Abort.Panic]:
            codes: darray[i64] = through_turns(state, 0)
            kinds: darray[i64] = [InquiryParts::kind_of(state, action) for action in state.rows.actions]
            InquiryParts::table(state, codes[:], kinds[:])

        # Likenesses and pivots for the judgements as the joins read them. Only the action last judged
        # is looked at again where nothing else changed.
        def likened_anew(state: mutable InquiryState&, rejoined: bool) -> (turned: bool, told: bool) can[Memory.Allocate, Abort.Panic]:
            turned, told = |state|
                turns: darray[i64] = state.turns.clone()
                table: InquiryTable = joined_table(state)
                last: i64 = table.kinds[table.kinds.count - 1]
                turned: bool = resembled(state, InquiryParts::aligned(table, turns[:]), -1 if rejoined else last)
                (turned, pivoted(state, InquiryParts::aligned(table, turns[:]), -1 if rejoined or turned or state.actions.stale else last))
            state.actions.stale <- false
            (turned, told)

    public:
        # Follow the last judgement, of an action judged for the first time where `fresh`: whether the
        # joins or likenesses changed, and whether the pivots did.
        def followed(state: mutable InquiryState&, fresh: bool) -> (turned: bool, told: bool) can[Memory.Allocate, Abort.Panic]:
            rejoined: bool = joined(state) or fresh
            return (rejoined, false) if not state.settings.ways.alike
            turned, told = likened_anew(state, rejoined)
            (turned or rejoined, told)

        # Read all judgements anew as they are counted.
        def sighted(state: mutable InquiryState&) -> void can[Memory.Allocate, Abort.Panic]:
            return if not InquiryParts::turned(state)
            state.sight.codes.resize(0)
            state.sight.kinds.resize(0)
            sight_from(state, 0)

        # Read the judgements from `first` on as they are counted, and add them to those read.
        def sight_from(state: mutable InquiryState&, first: usize) -> void can[Memory.Allocate, Abort.Panic]:
            return if not InquiryParts::turned(state)
            state.sight.kinds.extend([InquiryParts::kind_of(state, action) for action in state.rows.actions[first:]])
            codes: darray[i64] =
                turned: darray[i64] = through_turns(state, first)
                imaged(state, turned[:], state.sight.kinds[first:]) if any_likened(state) else turned
            state.sight.codes.extend(codes[:])

        # The view changed. Whether that changes which image reads first.
        def looked_elsewhere(state: mutable InquiryState&) -> bool can[Abort.Panic]:
            state.actions.stale <- true
            any_likened(state)

        # What is read of a situation for action `number`, or for one never judged where it is -1.
        def images(state: InquiryState&, number: i64) -> InquiryImages can[Memory.Allocate, Abort.Panic]:
            return InquiryImages{order: state.view.clone(), width: state.view.count, count: 1} if number < 0 or not InquiryParts::turned(state)
            turns: darray[i64] = images_of(state, InquiryParts::kind_of(state, number).usize())
            images_through(state, number, turns[:])
