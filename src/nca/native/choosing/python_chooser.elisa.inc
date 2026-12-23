"""
Choosers for Python callers. A function of the caller steps the experts without a library: it is given the expert's number, the
message and the answer before as bytes, and a bytearray each for the answer and for the confidence, a number of eight bytes.
What it raises ends the batch and is raised by the call.
"""
include "../public/routed_choosing.elisa"
include "../credit/calls.elisa.inc"

extern PyBytes_FromStringAndSize(bytes: uintptr, size: isize) -> py::Object?
extern PyByteArray_FromStringAndSize(bytes: uintptr, size: isize) -> py::Object?
extern PyByteArray_AsString(value: py::Object) -> uintptr
extern PyByteArray_Size(value: py::Object) -> isize

struct KeptChooser:
    memory: owned region
    state: mutable RoutedChooser @memory

# As `ChooserExpert`. Without a path the caller steps it, and `named` is what that step is called instead of a file's digest.
struct PythonExpert:
    path: view[u8]
    named: view[u8]
    input_type: view[u8]
    output_type: view[u8]
    cost: i64
    group: i64
    # Below nought for an expert that answers.
    leads_to: i64

# As `ChoosingTerms`, with -1 for no limit.
struct PythonChoosing:
    input_type: view[u8]
    output_type: view[u8]
    budget: i64
    step_budget: i64
    confidence: f64
    capacity: i64
    situation_capacity: i64
    offered: i64

struct ExpertRecord:
    confirmed: i64
    paid: f64
    asked: i64
    belief: f64

struct ExploringRecord:
    allowance: f64
    given_up: f64
    trust: darray[f64]

module PythonSteps:
    public:
        def stepped(steps: py::Object, expert: i64, message: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable view[f64]) -> i64 error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            number: py::Object = try PythonCalls::integer(expert)
            defer block:
                Py_DecRef(number)
            given: py::Object = get PyBytes_FromStringAndSize(address(message), message.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            before: py::Object = get PyBytes_FromStringAndSize(address(previous), previous.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(before)
            answer: py::Object = get PyByteArray_FromStringAndSize(address(output), output.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            nothing: u8[8] = [0 for _ in 0..<8]
            sureness: py::Object = get PyByteArray_FromStringAndSize(address(nothing[:]), 8) else raise NumberingError.Raised
            defer block:
                Py_DecRef(sureness)
            arguments: py::Object[5] = [number, given, before, answer, sureness]
            said: py::Object = try PythonCalls::applied(steps, arguments[:])
            defer block:
                Py_DecRef(said)
            length: i64 = try PythonValues::whole(said)
            raise NumberingError.Malformed if PyByteArray_Size(answer) != output.len.isize() or PyByteArray_Size(sureness) != 8
            for place, byte in filled(answer, output.len).enumerate() |output|:
                output[place] <- byte
            confidence[0] <- Binary64::little_endian(filled(sureness, 8))
            length

    private:
        def address(bytes: view[u8]) -> uintptr can[Abort.Panic, Unsafe.PointerCast]:
            return 0 if bytes.len == 0
            (&bytes[0]).cast[uintptr]

        # The bytes of a bytearray that nobody changes meanwhile.
        def filled(value: py::Object, count: usize) -> view[u8] can[Unsafe.PointerCast]:
            DynArrayView{data: PyByteArray_AsString(value).cast[u8&], len: count}

handler static CallerSteps(steps: py::Object) for ExpertSteps:
    def step(expert: i64, message: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable view[f64]) -> i64?:
        catch PythonSteps::stepped(steps, expert, message, previous, output, confidence):
            length: length
            # The error is Python's, and a length below nought ends the batch.
            error _: -1

module PythonChoosers:
    public:
        def signal_of(number: i64) -> DoubtSignal error[ChooserError]:
            match number:
                0: DoubtSignal.Given
                1: DoubtSignal.Seldom
                2: DoubtSignal.Stale
                _: raise ChooserError.Setting

        def expert_of(expert: PythonExpert) -> ChooserExpert:
            step: ChooserStep = ChooserStep.Program(expert.named) if expert.path.len == 0 else ChooserStep.Library(ChooserLibrary{path: expert.path, digest: expert.named})
            ChooserExpert{step: step, input_type: expert.input_type, output_type: expert.output_type, cost: expert.cost, group: expert.group, leads_to: limit(expert.leads_to)}

        def terms_of(terms: PythonChoosing) -> ChoosingTerms:
            ChoosingTerms{input_type: terms.input_type, output_type: terms.output_type, budget: terms.budget, step_budget: limit(terms.step_budget), confidence: terms.confidence, capacity: terms.capacity, situation_capacity: terms.situation_capacity, offered: limit(terms.offered)}

    private:
        def limit(number: i64) -> i64?:
            return null if number == -1
            number

def open_chooser(describer: view[u8], digest: view[u8], setting: ChooserSetting, signals: view[i64]) -> KeptChooser error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    kinds: darray[DoubtSignal] = [try PythonChoosers::signal_of(signal) for signal in signals]
    region memory(4096)
    KeptChooser{memory: move memory, state: try RoutedChoosers::opened(ChooserLibrary{path: describer, digest: digest}, setting, kinds[:])}

def install_expert(kept: mutable KeptChooser&, expert: PythonExpert, key: view[f64], doubts: view[f64]) -> i64 error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    try RoutedChoosers::installed(&kept.state, PythonChoosers::expert_of(expert), key, doubts)

def add_expert_key(kept: mutable KeptChooser&, expert: i64, key: view[f64]) -> void error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    try RoutedChoosers::key_added(&kept.state, expert, key)

def explore_groups(kept: mutable KeptChooser&, groups: view[i64], terms: ExploringTerms) -> i64 error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    try RoutedChoosers::explored(&kept.state, groups, terms)

def choose_experts(kept: mutable KeptChooser&, terms: PythonChoosing, payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], steps: py::Object) -> ChoosingOutcome error[ChoosingFailure] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    can ExpertSteps with CallerSteps(steps):
        return try RoutedChoosers::chosen(&kept.state, ObservationBatch{payload: payload, ends: ends, feedback: feedback}, PythonChoosers::terms_of(terms), AnswerRoom{output: output, lengths: lengths, choices: choices}) can Global{Read,Write}

def chooser_size(kept: KeptChooser&) -> i64:
    RoutedChoosers::count(&kept.state)

def expert_record(kept: KeptChooser&, expert: i64) -> ExpertRecord error[ChooserError] can[Abort.Panic]:
    raise ChooserError.Unknown if expert < 0 or expert >= RoutedChoosers::count(&kept.state)
    ExpertRecord{confirmed: kept.state.learned.confirmed[expert], paid: kept.state.learned.paid[expert], asked: kept.state.learned.taken[expert], belief: RoutedChoosers::belief(&kept.state, expert)}

def exploring_record(kept: KeptChooser&, exploring: i64) -> ExploringRecord error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    raise ChooserError.Unknown if exploring < 0 or exploring >= kept.state.learned.allowances.count.i64()
    signals: usize = kept.state.exploring.kinds.count
    ExploringRecord{allowance: kept.state.learned.allowances[exploring], given_up: kept.state.learned.given_up[exploring], trust: kept.state.learned.trust[exploring.usize() * signals:(exploring.usize() + 1) * signals].clone()}

def chooser_state(kept: mutable KeptChooser&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
    state: ChooserState = RoutedChoosers::state(&kept.state)
    ChooserStates::saved(&state)

def restore_chooser(kept: mutable KeptChooser&, image: view[u8]) -> void error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    state: ChooserState = try ChooserStates::opened(image)
    try RoutedChoosers::restored(&kept.state, &state)

def alike_states(left: view[u8], right: view[u8]) -> bool error[ChooserError] can[Memory.Allocate, Abort.Panic]:
    first: ChooserState = try ChooserStates::opened(left)
    second: ChooserState = try ChooserStates::opened(right)
    ChooserStates::alike(&first, &second)
