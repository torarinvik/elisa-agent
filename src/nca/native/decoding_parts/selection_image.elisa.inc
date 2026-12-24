"""
What a selection among automata has gathered, as bytes that can be kept in a file and opened again. Eight bytes name the
format and its version. Then come the rule, the base with its alphabet, each candidate's score with what rounding dropped
from it, and how many readings there were, every table as its length and its values, all little-endian, and last the SHA-256
digest of what precedes it.

The automata are not saved: they belong to the program, which gives each one again when a length is met. Nor is the reading
taken last, on which every candidate should be scored before the selection is saved.
"""
include "./evidence_selection.elisa.inc"
include "../learning/learner_rows.elisa.inc"

module SelectionImage:
    private:
        # "PRIORED" and the format's number.
        const Format: i64 = 0x0144_4552_4F49_5250

        def headed(selection: EvidenceSelection&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[4] =
                clip: f64 = get selection.rule.clip else 0.0
                [Format, learner_number_bits(selection.rule.tolerance).i64(), learner_number_bits(clip).i64(), learner_number_bits(selection.rule.alpha).i64()]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def real_at(body: view[u8], place: mutable usize&) -> f64 error[SavedLearnerError] can[Abort.Panic]:
            bits: i64 = try LearnerBytes::number_at(body, place)
            learner_number(bits.u64())

        def rule_at(body: view[u8], place: mutable usize&) -> SelectionRule error[SavedLearnerError] can[Abort.Panic]:
            tolerance: f64 = try real_at(body, place)
            clip: f64 = try real_at(body, place)
            alpha: f64 = try real_at(body, place)
            SelectionRule{tolerance: tolerance, clip: clip if clip != 0.0 else null, alpha: alpha}

        # Whether a score may stand with what was dropped from it: no evidence at all, or both finite.
        def scored(score: f64, correction: f64) -> bool:
            score == UNREACHABLE or (finite(score) and finite(correction))

        # The selection as it was opened, without any reading.
        def begun(body: view[u8], place: mutable usize&, candidates: usize) -> EvidenceSelection error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if (try LearnerBytes::number_at(body, place)) != Format
            rule: SelectionRule = try rule_at(body, place)
            alphabet: darray[i64] = try LearnerBytes::numbers_at(body, place)
            base: mutable darray[f64] = []
            try LearnerRows::fill_reals(&base, body, place)
            try EvidenceSelections::opened(base[:], alphabet[:], candidates.i64(), rule) else raise SavedLearnerError.Damaged

        # The same with what the readings gave it.
        def gathered(selection: mutable EvidenceSelection, body: view[u8], place: mutable usize&, candidates: usize) -> EvidenceSelection error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            _ = |selection, place|
                try LearnerRows::fill_reals(&selection.scores, body, place)
                try LearnerRows::fill_reals(&selection.corrections, body, place)
                selection.count <- try LearnerBytes::number_at(body, place)
            raise SavedLearnerError.Damaged if selection.scores.count != candidates or selection.corrections.count != candidates or selection.count < 0 or place != body.len
            raise SavedLearnerError.Damaged if any candidate, score in selection.scores.enumerate() where not scored(score, selection.corrections[candidate])
            move selection

    public:
        def saved(selection: EvidenceSelection&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerRows::with_reals(LearnerBytes::with_numbers(headed(selection), selection.alphabet[:]), selection.base[:])
            LearnerBytes::sealed(LearnerBytes::with_number(LearnerRows::with_reals(LearnerRows::with_reals(told, selection.scores[:]), selection.corrections[:]), selection.count))

        # The selection that an image holds among so many candidates, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8], candidates: usize) -> EvidenceSelection error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            place: mutable usize = 0
            try gathered(try begun(LearnerBytes::body(image), &place, candidates), LearnerBytes::body(image), &place, candidates)
