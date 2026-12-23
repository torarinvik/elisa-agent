"""
What learning by parts asks of its caller, who has the cases and the rules (THEORY §82).

Learners, places and cases are numbers of the caller's. Each learner keeps its rules under numbers of its own: 0 for the
rule of whole answers, 1 for one that is only looked at, 2 + 2p for the rule it fitted at place p, and 3 + 2p for one it
took there. A rule put under a number replaces the one before it.
"""

const enum PartsQuestion of i64:
    # Fit the rule of the place `other` to `cases` and keep it as `rule`. Place -1 stands for whole answers, whose cases are
    # all those the learner was given.
    Fit = 0
    # How many questions `rule` asks.
    Asked = 1
    # Whether `rule` is right on the case `cases[0]` of the learner `other`: 1 or 0.
    Right = 2
    # Whether what `rule` would be right to give in the case `other` is right in the case `cases[0]`: 1 or 0.
    Agree = 3
    # Keep as `rule` the rule `cases[0]` of the learner `other`.
    Take = 4
    # Keep as `rule` the kept rule `cases[0]` as the rule of the place `other`.
    Bind = 5
    # The number of what was met in the case `cases[0]`, the same for the same.
    Met = 6
    # The learner's number of the place `cases[0]` of the learner `other`.
    Place = 7
    # The learner's number of the case `cases[0]` of the learner `other`, or -1 where it has none.
    Known = 8
    # The same, and gives the case a number where it has none.
    Hold = 9

effect PartsCaller:
    def ask(question: i64, learner: i64, rule: i64, other: i64, cases: view[i64]) -> i64

error PartsError:
    # Numbers do not fit together.
    Malformed
    # The caller could not go on, or answered what was not asked.
    Stopped

module PartsAnswers:
    public:
        # The caller cannot go on.
        const Stopped: i64 = -2

        # An answer that may not be less than `least`.
        def asked(question: PartsQuestion, learner: i64, rule: i64, other: i64, cases: view[i64], least: i64) -> i64 error[PartsError] can[PartsCaller, Abort.Panic]:
            answer: i64 = PartsCaller.ask(question.i64(), learner, rule, other, cases)
            raise PartsError.Stopped if answer < least
            answer

        # An answer about one case, place or rule.
        def about(question: PartsQuestion, learner: i64, rule: i64, other: i64, one: i64, least: i64) -> i64 error[PartsError] can[PartsCaller, Abort.Panic]:
            row: i64[1] = [one]
            try asked(question, learner, rule, other, row[:], least)
