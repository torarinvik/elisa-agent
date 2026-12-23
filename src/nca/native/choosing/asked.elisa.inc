"""
Actions and things that a caller is asked about when one is to be chosen (THEORY §87.2, §87.3): how far each signal doubts the
estimate of an action, and how fast a thing is moving and what a turn at it costs.
"""
include "./allowances.elisa.inc"
include "./tallies.elisa.inc"

error AskedError:
    # The caller has ended the choice.
    Stopped

effect SignalCaller:
    # How strongly a signal says that the estimate of an action is in doubt. Below 0 ends the choice.
    def doubt(action: i64, signal: i64, told: mutable f64&) -> i64

effect PracticeCaller:
    # How fast a thing is moving, or less than nought where that is not known. Below 0 ends the choice.
    def speed(item: i64, told: mutable f64&) -> i64

    def cost(item: i64, told: mutable f64&) -> i64

module AskedChoices:
    private:
        def doubted(action: i64, signal: i64) -> f64 error[AskedError] can[SignalCaller]:
            told: mutable f64 = 0.0
            raise AskedError.Stopped if SignalCaller.doubt(action, signal, &told) < 0
            told

        def speed_of(item: i64) -> f64 error[AskedError] can[PracticeCaller]:
            told: mutable f64 = 0.0
            raise AskedError.Stopped if PracticeCaller.speed(item, &told) < 0
            told

        def cost_of(item: i64) -> f64 error[AskedError] can[PracticeCaller]:
            told: mutable f64 = 0.0
            raise AskedError.Stopped if PracticeCaller.cost(item, &told) < 0
            told

        # The first of some things whose speed is not known, or else the one that moves fastest for its cost.
        def fastest(count: i64) -> usize error[AskedError] can[PracticeCaller, Memory.Allocate, Abort.Panic]:
            speeds: darray[f64] =
                for item in 0..<count |speeds: darray[f64] = []| -> speeds:
                    speed: f64 = try speed_of(item)
                    return item.usize() if speed < 0.0
                    speeds.push(speed)
            costs: darray[f64] =
                for item in 0..<count |costs: darray[f64] = []| -> costs:
                    costs.push(try cost_of(item))
            PracticeBooks::fastest(speeds[:], costs[:])

    public:
        # What each signal says of each action, a row for each. Of an action above the limit on risk nobody is asked.
        def signalled(offers: view[ActionOffer], signals: i64, risk_limit: f64) -> darray[f64] error[AskedError] can[SignalCaller, Memory.Allocate]:
            for action, offer in offers.enumerate() |rows: darray[f64] = []| -> rows:
                for signal in 0..<signals |rows|:
                    rows.push((try doubted(action.i64(), signal)) if offer.risk <= risk_limit else 0.0)

        # The place of the thing to practise at the turn that this begins. Every BACK-th returns to the one longest unpractised.
        def practised(book: mutable PracticeBook&, back: i64, numbers: view[i64]) -> i64 error[AskedError] can[PracticeCaller, Memory.Allocate, Abort.Panic]:
            requires numbers.len > 0
            place: usize = PracticeBooks::neglected(book, numbers) if PracticeBooks::begun(book, back) else try fastest(numbers.len.i64())
            PracticeBooks::practised(book, numbers[place])
            place.i64()
