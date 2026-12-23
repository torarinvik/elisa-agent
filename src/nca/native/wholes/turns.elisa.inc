"""
Choosers heard in turn (THEORY §60.5): what a later one holds against a candidate counts only among the candidates that the
earlier ones hold level.
"""
error TurnError:
    # The caller ended the choice.
    Stopped

effect ChooserCaller:
    # Adds what a chooser holds against a candidate, what counts most first. An answer less than 0 ends the choice.
    def against(chooser: i64, candidate: i64, held: mutable darray[f64]&) -> i64

module ChooserTurns:
    private:
        def held_by(chooser: i64, candidate: i64) -> darray[f64] error[TurnError] can[ChooserCaller, Memory.Allocate]:
            held: mutable darray[f64] = []
            raise TurnError.Stopped if ChooserCaller.against(chooser, candidate, &held) < 0
            held

        # Less than 0 where the first is held less against than the second, more where it is held more, and 0 where they are
        # level. Of two where one goes on after the other ends, the shorter is held less.
        def compared(first: view[f64], second: view[f64]) -> i64 can[Abort.Panic]:
            for place, held in first.enumerate():
                return 1 if place >= second.len or held > second[place]
                return -1 if held < second[place]
            return -1 if first.len < second.len
            0

    public:
        # The candidates that a chooser holds least against among some.
        def least(chooser: i64, among: view[i64]) -> darray[i64] error[TurnError] can[ChooserCaller, Memory.Allocate, Abort.Panic]:
            for candidate in among |level: darray[i64] = [], best: darray[f64] = []| -> level:
                held: darray[f64] = try held_by(chooser, candidate)
                order: i64 = compared(held[:], best[:]) if level.count > 0 else -1
                level.resize(0) if order < 0
                level.push(candidate) if order <= 0
                best <- held if order < 0 else best

        # The candidates, of `count`, that so many choosers heard in turn leave level. A later one is asked only about what the
        # earlier ones leave, and none once a single candidate is left.
        def level(choosers: i64, count: i64) -> darray[i64] error[TurnError] can[ChooserCaller, Memory.Allocate, Abort.Panic]:
            for chooser in 0..<choosers |left: darray[i64] = [candidate for candidate in 0..<count]| -> left:
                break if left.count < 2 and chooser > 0
                left <- try least(chooser, left[:])
