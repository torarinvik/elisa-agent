"""
What teaching asks of its caller, who has the episodes, the teacher and the helpers (THEORY §52).

Observations are numbered from 0 in the order in which they are first met. A choice is a number: an action's, from 0 on,
where 0 stands for no action, or -1 - h for what helper h answered at this step.
"""

const enum TeachingQuestion of i64:
    # An episode begins. The answer has no meaning.
    Begin = 0
    # The next observation, or -1 where the episode is over.
    Observe = 1
    # What the helper of this number answers after the history: an action, `Refused`, or `Unlike` for something that is no
    # action that the teacher could choose.
    Help = 2
    # The teacher's action after the history.
    Show = 3
    # Whether the teacher lets this choice stand after the history.
    Judge = 4
    # How many steps pass before the teacher takes over.
    Delay = 5
    # This choice takes effect. The answer has no meaning.
    Act = 6
    # The action that the teacher showed last takes effect. The answer has no meaning.
    Follow = 7
    # The teacher's action after a history that did not occur.
    Answer = 8

module TeachingAnswers:
    public:
        const Over: i64 = -1
        const Refused: i64 = -2
        const Unlike: i64 = -3
        # The caller cannot go on.
        const Stopped: i64 = -4

effect TeachingCaller:
    # `history` has the observations of the episode so far, or for `Answer` the history asked about.
    def ask(question: i64, number: i64, history: view[i64]) -> i64

error TeachingError:
    # A limit is not positive, or numbers do not fit together.
    Malformed
    # The caller could not go on, or answered what was not asked.
    Stopped

module Teachers:
    public:
        # An answer that may not be less than `least`.
        def asked(question: TeachingQuestion, number: i64, history: view[i64], least: i64) -> i64 error[TeachingError] can[TeachingCaller, Abort.Panic]:
            answer: i64 = TeachingCaller.ask(question.i64(), number, history)
            raise TeachingError.Stopped if answer < least
            answer
