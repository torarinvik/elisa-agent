"""
Labelled cases as the kernels that learn from them take them.
"""
include "../public/learned_values.elisa"
include "../intervals/fitting.elisa.inc"

# Only equal numbers are compared, and nobody is asked for a cut or a boundary.
handler static NobodyMeasures() for IntervalCaller:
    def measure(row: i64, measured: mutable f64&) -> i64:
        -1
    def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64:
        -1
    def place(lower: f64, upper: f64, boundary: mutable f64&) -> i64:
        -1

module LearnedCases:
    public:
        # Equal keys as equal numbers from nought on, in the order in which they come first.
        def numbered(keys: view[ValueKey]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for key in keys |numbers: darray[i64] = [], known: NumberMap = NumberMaps::empty()| -> numbers:
                number: i64 = NumberMaps::found(&known, key.number.i64(), known.used.i64())
                NumberMaps::put(&known, key.number.i64(), number)
                numbers.push(number)

        def code_key(code: usize) -> ValueKey error[LearningError] can[LearnedHost]:
            value: ValueNumber = get LearnedHost.code(code) else raise LearningError.Codes
            get LearnedHost.key(value) else raise LearningError.Codes

        def placed(placing: CutPlacing) -> BoundaryPlacing:
            BoundaryPlacing.Upper if placing == CutPlacing.Upper else BoundaryPlacing.Middle

        # How many different numbers there are among such.
        def count(numbers: view[i64]) -> i64:
            (max(high, number + 1) for number in numbers with high: i64 = 0)

        # A limit as the kernels take it, where more than any count is no limit.
        def limit(most: usize) -> i64:
            min(most, 1 << 62).i64()
