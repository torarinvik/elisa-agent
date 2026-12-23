"""
A search for votes as bytes, to be kept and opened again (THEORY §31.9). It holds which levels are spent, so open the form that
was saved last and only once: a budget that is opened twice, or from an older form, is spent twice. Where that cannot be
ruled out keep an `AcquisitionHistory`. The routes of a certified vote are the caller's to keep.
"""
include "./votes.elisa.inc"
include "../../learning/learner_bytes.elisa.inc"

module SearchImages:
    public:
        def saved(search: EnsembleSearch&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            head: i64[13] = [Format, learner_number_bits(search.terms.tolerance).i64(), learner_number_bits(search.terms.confidence).i64(), search.terms.validation_cases, search.terms.batch_limit, search.terms.known_decisions, search.controls, search.training, search.decisions, search.requests, search.labels, search.evaluations, search.tests]
            LearnerBytes::sealed(LearnerBytes::with_numbers(LearnerBytes::with_numbers([], head[:]), search.counts[:]))

        def restored(image: view[u8]) -> EnsembleSearch error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            head, counts = try tables(LearnerBytes::body(image))
            raise SavedLearnerError.Damaged if head.count != 13 or head[0] != Format or any number in head[8:13] where number < 0
            terms: CertificationTerms = CertificationTerms{tolerance: learner_number(head[1].u64()), confidence: learner_number(head[2].u64()), validation_cases: head[3], batch_limit: head[4], known_decisions: head[5]}
            raise SavedLearnerError.Damaged if not EnsembleSearches::fits(terms, counts[:], head[6], head[7])
            EnsembleSearch{terms: terms, counts: counts, controls: head[6], training: head[7], decisions: head[8], requests: head[9], labels: head[10], evaluations: head[11], tests: head[12]}

    private:
        # "ENSEMBL" with the format's number.
        const Format: i64 = 0x014C424D45534E45

        # The two tables of numbers that the image consists of.
        def tables(body: view[u8]) -> (head: darray[i64], counts: darray[i64]) error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            head, counts, stop =
                place: mutable usize = 0
                head: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                counts: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                (head, counts, place)
            raise SavedLearnerError.Damaged if stop != body.len
            (head, counts)
