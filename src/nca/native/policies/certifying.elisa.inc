"""
Declaring policies safe one after another by an audit of each (THEORY §17.6, `NCA.fixed_sequence_le`).

An audit says how many cases a policy answered and how many of these it got wrong.
"""
include "std:collections.elisa"
include "estimation/confidence/binomial.elisa"
include "./stopping.elisa.inc"

struct Audit layout(c):
    answered: i64
    wrong: i64

struct JudgedPolicy:
    place: i64
    answered: i64
    upper: f64

module Certifying:
    private:
        def sound(audits: view[Audit], level: f64) -> bool can[Abort.Panic]:
            level > 0.0 and level < 1.0 and not (any audit in audits where audit.wrong < 0 or audit.wrong > audit.answered)

        # An upper bound on the rate of wrong answers.
        def upper(audit: Audit, level: f64) -> f64:
            1.0 if audit.wrong >= audit.answered else BinomialBound::clopper_upper(audit.wrong, audit.answered, level)

        def surer(left: JudgedPolicy, right: JudgedPolicy) -> bool:
            return left.upper < right.upper if left.upper != right.upper
            left.answered > right.answered or (left.answered == right.answered and left.place < right.place)

    public:
        # Whether an audit proves the rate of wrong answers to be at most `tolerance`.
        def within(audit: Audit, level: f64, tolerance: f64) -> bool:
            return tolerance >= 1.0 if not (tolerance > 0.0 and tolerance < 1.0)
            audit.wrong < audit.answered and BinomialBound::cdf_above(audit.wrong, audit.answered, tolerance) < level

        # How many policies are declared safe in an order, up to the first that is not.
        def declared(audits: view[Audit], order: view[i64], level: f64, tolerance: f64) -> i64 error[PolicyError] can[Abort.Panic]:
            for policy, place in order.enumerate() |safe: i64 = 0| -> safe:
                raise PolicyError.Malformed if place < 0 or place >= audits.len.i64() or not sound(audits[place:place + 1], level)
                break if not within(audits[place], level, tolerance)
                safe <- policy.i64() + 1

        # The policies by how surely they are declared safe: by the upper bound, and then those that answered the most first.
        def ordered(audits: view[Audit], level: f64) -> darray[i64] error[PolicyError] can[Memory.Allocate, Abort.Panic]:
            raise PolicyError.Malformed if not sound(audits, level)
            judged: mutable darray[JudgedPolicy] = [JudgedPolicy{place: place.i64(), answered: audit.answered, upper: upper(audit, level)} for place, audit in audits.enumerate()]
            sort[JudgedPolicy](judged, surer)
            [one.place for one in judged]
