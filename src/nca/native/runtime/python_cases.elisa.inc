"""
Plans of experts that are Python objects, over many cases (THEORY §34). The values stay the caller's objects and go by their
places in a list, of which the first stands for what nobody reads. What Python raises ends the run: nobody is asked afterwards.
"""
include "../credit/calls.elisa.inc"
include "../public/kernel_types.elisa"
include "./plan_cases.elisa.inc"

extern PyObject_IsInstance(value: py::Object, kinds: py::Object) -> i32
extern PySequence_List(value: py::Object) -> py::Object?

# What the tuple of a caller holds: functions, and behind them three values.
const enum CasesHeld of i64:
    # Admits an expert, and says whether it declares what it reads.
    Admitted = 0
    # What an expert answers to a tuple of inputs, under a ledger or None.
    Asked = 1
    # The list of what an expert answers to a tuple of columns, or None where it has to be asked about each row.
    Together = 2
    # What an expert reads of an input and what matters of it, by what is read of its answer and what matters.
    Wanted = 3
    # What is wanted of an element, by what is wanted of its sequence, its place and the length.
    Element = 4
    # A key for an expert's answer to a tuple of inputs, or None.
    Key = 5
    # Whether the answer with a key is known, as a `KnownAnswer`, and the answer.
    Known = 6
    # Hears the answer to a key, and in a list the known one that it is compared with.
    Keep = 7
    # Charges a ledger for an expert's answer, by how much of it matters and a tuple of inputs.
    Charge = 8
    # Raises that an answer needs more than a run over many cases gives, by the expert.
    Refuse = 9
    # What stands for nothing of a value.
    Nothing = 10
    # The kinds of answers that are refused.
    Refused = 11
    # What stands for all of a value, and for no ledger.
    None = 12

const enum KnownAnswer of i64:
    Unknown = 0
    # The answer is used as it is.
    Used = 1
    # The expert is asked again, to compare.
    Checked = 2

# What a run over many cases holds of its caller's.
struct HeldCases:
    caller: py::Object
    experts: py::Object
    # A ledger for each case, or None.
    ledgers: py::Object
    values: py::Object
    # The elements of the sequence that is being opened, alone in a list.
    opened: py::Object
    # What experts may want of a value, by its number, and the numbers.
    demands: py::Object
    demand_numbers: py::Object
    # The keys of answers, or None where nothing is kept, and their numbers.
    keys: py::Object
    key_numbers: py::Object
    # The cases of the rows that an expert is asked about next.
    owners: mutable darray[i64]
    # Which experts declare what they read.
    declares: darray[bool]
    # The known answers that are compared with new ones, by the numbers of their keys.
    compared: mutable NumberMap

module PythonCases:
    private:
        const Unread: ValueNumber = ValueNumber{number: 0}

        def has_raised() -> bool:
            PyErr_Occurred() != null

        def held(cases: HeldCases&, place: CasesHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(cases.caller, place.i64().isize())

        def new_list() -> py::Object error[NumberingError]:
            get PyList_New(0) else raise NumberingError.Raised

        def value(cases: HeldCases&, message: ValueNumber) -> py::Object error[NumberingError]:
            try PythonCalls::listed(cases.values, message.number)

        # Keeps a value, which the list then has alone.
        def kept_value(cases: HeldCases&, value: py::Object) -> ValueNumber error[NumberingError]:
            try PythonCalls::append_new(cases.values, value)
            ValueNumber{number: PyList_Size(cases.values).i64() - 1}

        # The ledger of a case, or None.
        def ledger(cases: HeldCases&, owner: i64) -> py::Object error[NumberingError]:
            return cases.ledgers if Py_IsNone(cases.ledgers) != 0
            try PythonCalls::listed(cases.ledgers, owner)

        # A tuple of so many values from one on, each `step` after the one before.
        def tuple_of(cases: HeldCases&, values: view[ValueNumber], first: i64, step: i64, count: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(count.isize()) else raise NumberingError.Raised
            for place in 0..<count:
                item: py::Object = try value(cases, values[first + place * step])
                Py_IncRef(item)
                raise NumberingError.Raised if PyTuple_SetItem(made, place.isize(), item) != 0
            made

        def row_of(cases: HeldCases&, table: CaseTable, row: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            try tuple_of(cases, table.values, row * table.arity, 1, table.arity)

        # Each input as a list of its values in all rows.
        def columns_of(cases: HeldCases&, table: CaseTable) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(table.arity.isize()) else raise NumberingError.Raised
            for input in 0..<table.arity:
                column: py::Object = try new_list()
                raise NumberingError.Raised if PyTuple_SetItem(made, input.isize(), column) != 0
                for row in 0..<table.count:
                    raise NumberingError.Raised if PyList_Append(column, try value(cases, table.values[row * table.arity + input])) != 0
            made

        # Whether an answer is a question, or one of several steps.
        def is_refused(cases: HeldCases&, answer: py::Object) -> bool error[NumberingError]:
            refused: i32 = PyObject_IsInstance(answer, try held(cases, CasesHeld.Refused))
            raise NumberingError.Raised if refused < 0
            refused != 0

        # Keeps an answer, unless it needs what such a run does not give.
        def answer_kept(cases: HeldCases&, expert: py::Object, answer: py::Object) -> Asked error[NumberingError]:
            Py_IncRef(answer)
            kept: ValueNumber = try kept_value(cases, answer)
            if try is_refused(cases, answer):
                Py_DecRef(get PyObject_CallOneArg((try held(cases, CasesHeld.Refuse)), expert) else raise NumberingError.Raised)
                raise NumberingError.Raised
            Asked.Answered(kept)

        def row_answer(cases: HeldCases&, expert: py::Object, table: CaseTable, row: i64, owner: i64) -> Asked error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try row_of(cases, table, row)
            defer block:
                Py_DecRef(inputs)
            arguments: py::Object[3] = [expert, inputs, try ledger(cases, owner)]
            answer: py::Object = try PythonCalls::applied((try held(cases, CasesHeld.Asked)), arguments[:])
            defer block:
                Py_DecRef(answer)
            try answer_kept(cases, expert, answer)

        # What the expert answers to all rows at once, or None.
        def told_together(cases: HeldCases&, expert: py::Object, table: CaseTable) -> py::Object error[NumberingError] can[Abort.Panic]:
            columns: py::Object = try columns_of(cases, table)
            defer block:
                Py_DecRef(columns)
            arguments: py::Object[3] = [expert, columns, cases.ledgers]
            try PythonCalls::applied((try held(cases, CasesHeld.Together)), arguments[:])

        def all_answered(cases: HeldCases&, expert: py::Object, table: CaseTable, answers: mutable view[Asked]) -> void error[NumberingError] can[Abort.Panic]:
            told: py::Object = try told_together(cases, expert, table)
            defer block:
                Py_DecRef(told)
            for row in 0..<table.count |answers|:
                if Py_IsNone(told) != 0:
                    answers[row] <- try row_answer(cases, expert, table, row, cases.owners[row])
                else:
                    answers[row] <- try answer_kept(cases, expert, try PythonCalls::listed(told, row))

        # An element of the sequence, or the end. The first one asked for opens it.
        def element_at(cases: HeldCases&, sequence: ValueNumber, place: i64) -> Element error[NumberingError]:
            if place == 0:
                elements: py::Object = get PySequence_List(try value(cases, sequence)) else raise NumberingError.Raised
                raise NumberingError.Raised if PyList_SetItem(cases.opened, 0, elements) != 0
            elements: py::Object = try PythonCalls::listed(cases.opened, 0)
            return Element.End if place >= PyList_Size(elements).i64()
            element: py::Object = try PythonCalls::listed(elements, place)
            Py_IncRef(element)
            Element.Found(try kept_value(cases, element))

        def list_of(cases: HeldCases&, elements: view[ValueNumber]) -> ValueNumber error[NumberingError]:
            made: py::Object = try new_list()
            for element in elements:
                raise NumberingError.Raised if PyList_Append(made, try value(cases, element)) != 0
            try kept_value(cases, made)

        handler static ObjectMessages(cases: mutable HeldCases&) for MessageHost:
            # A run over many cases asks through `CaseHost`.
            def invoke(expert: ExpertNumber, inputs: view[ValueNumber]) -> Asked:
                Asked.Failed

            def element(sequence: ValueNumber, place: i64) -> Element:
                return Element.Malformed if has_raised()
                catch element_at(cases, sequence, place):
                    found: found
                    error _: Element.Malformed

            def joined(elements: view[ValueNumber]) -> ValueNumber:
                return Unread if has_raised()
                catch list_of(cases, elements):
                    made: made
                    error _: Unread

        handler static ObjectExperts(cases: mutable HeldCases&) for CaseHost:
            def invoke_all(expert: ExpertNumber, table: CaseTable, answers: mutable view[Asked]) -> void:
                return if has_raised()
                catch asked_all(cases, expert, table, answers):
                    _: pass
                    error _: pass

        def asked_all(cases: HeldCases&, expert: ExpertNumber, table: CaseTable, answers: mutable view[Asked]) -> void error[NumberingError] can[Abort.Panic]:
            try all_answered(cases, (try PythonCalls::listed(cases.experts, expert.number)), table, answers)

        # A demand by its number: all, nothing, or a part.
        def demand_of(number: i64) -> AnswerDemand:
            if number == 0:
                AnswerDemand.Everything
            elif number == 1:
                AnswerDemand.Nothing
            else:
                AnswerDemand.Part(number)

        def number_of(demand: AnswerDemand) -> i64:
            match demand:
                AnswerDemand.Everything: 0
                AnswerDemand.Nothing: 1
                AnswerDemand.Part(number): number

        def spoken(cases: HeldCases&, demand: AnswerDemand) -> py::Object error[NumberingError]:
            try PythonCalls::listed(cases.demands, number_of(demand))

        # What a function of the caller's answered about a demand. Equal ones have one number.
        def understood(cases: HeldCases&, answer: py::Object) -> AnswerDemand error[NumberingError]:
            demand_of(try PythonCalls::numbered(answer, cases.demand_numbers, cases.demands))

        def input_demand(cases: HeldCases&, expert: i64, input: i64, wanted: CaseDemand) -> CaseDemand error[NumberingError] can[Abort.Panic]:
            place: py::Object = try PythonCalls::integer(input)
            defer block:
                Py_DecRef(place)
            arguments: py::Object[4] = [try PythonCalls::listed(cases.experts, expert), place, try spoken(cases, wanted.read), try spoken(cases, wanted.matters)]
            answer: py::Object = try PythonCalls::applied((try held(cases, CasesHeld.Wanted)), arguments[:])
            defer block:
                Py_DecRef(answer)
            CaseDemand{read: try understood(cases, try PythonValues::item(answer, 0)), matters: try understood(cases, try PythonValues::item(answer, 1))}

        def element_demand(cases: HeldCases&, wanted: AnswerDemand, place: i64, length: i64) -> AnswerDemand error[NumberingError] can[Abort.Panic]:
            return wanted if not (wanted is AnswerDemand.Part(_))
            at: py::Object = try PythonCalls::integer(place)
            defer block:
                Py_DecRef(at)
            size: py::Object = try PythonCalls::integer(length)
            defer block:
                Py_DecRef(size)
            arguments: py::Object[3] = [try spoken(cases, wanted), at, size]
            answer: py::Object = try PythonCalls::applied((try held(cases, CasesHeld.Element)), arguments[:])
            defer block:
                Py_DecRef(answer)
            try understood(cases, answer)

        const Everything: CaseDemand = CaseDemand{read: AnswerDemand.Everything, matters: AnswerDemand.Everything}
        const Nothing: CaseDemand = CaseDemand{read: AnswerDemand.Nothing, matters: AnswerDemand.Nothing}

        handler static ObjectDemands(cases: mutable HeldCases&) for CaseDemands:
            def of_input(expert: ExpertNumber, input: i64, wanted: CaseDemand) -> CaseDemand:
                return Nothing if has_raised()
                return Everything if not cases.declares[expert.number]
                catch input_demand(cases, expert.number, input, wanted):
                    demand: demand
                    error _: Nothing

            def of_element(wanted: CaseDemand, place: i64, length: i64) -> CaseDemand:
                return Nothing if has_raised()
                catch both_of_element(cases, wanted, place, length):
                    demand: demand
                    error _: Nothing

        def both_of_element(cases: HeldCases&, wanted: CaseDemand, place: i64, length: i64) -> CaseDemand error[NumberingError] can[Abort.Panic]:
            CaseDemand{read: try element_demand(cases, wanted.read, place, length), matters: try element_demand(cases, wanted.matters, place, length)}

        # The number of the key for a row, or one that no other row has where there is none.
        def key_number(cases: HeldCases&, expert: py::Object, table: CaseTable, row: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try row_of(cases, table, row)
            defer block:
                Py_DecRef(inputs)
            arguments: py::Object[3] = [expert, inputs, cases.ledgers]
            key: py::Object = try PythonCalls::applied((try held(cases, CasesHeld.Key)), arguments[:])
            defer block:
                Py_DecRef(key)
            return try PythonCalls::numbered(key, cases.key_numbers, cases.keys) if Py_IsNone(key) == 0
            raise NumberingError.Raised if PyList_Append(cases.keys, key) != 0
            PyList_Size(cases.keys).i64() - 1

        def key_numbers(cases: HeldCases&, expert: ExpertNumber, table: CaseTable, keys: mutable view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            asked: py::Object = try PythonCalls::listed(cases.experts, expert.number)
            for row in 0..<table.count |keys|:
                keys[row] <- try key_number(cases, asked, table, row)

        # What the caller says is known for a key, or null where the row has none.
        def known_of(cases: HeldCases&, number: i64) -> py::Object? error[NumberingError]:
            key: py::Object = try PythonCalls::listed(cases.keys, number)
            return null if Py_IsNone(key) != 0
            get PyObject_CallOneArg((try held(cases, CasesHeld.Known)), key) else raise NumberingError.Raised

        # The answer that is known for a key, if it is to be used. One that is to be compared is put aside.
        def known_answer(cases: mutable HeldCases&, number: i64) -> ValueNumber? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            found: py::Object = get (try known_of(cases, number)) else return null
            defer block:
                Py_DecRef(found)
            try used_answer(cases, number, found)

        def used_answer(cases: mutable HeldCases&, number: i64, found: py::Object) -> ValueNumber? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            place, compared =
                way: i64 = try PythonValues::whole(try PythonValues::item(found, 0))
                return null if way == KnownAnswer.Unknown.i64()
                answer: py::Object = try PythonValues::item(found, 1)
                Py_IncRef(answer)
                (try kept_value(cases, answer), way == KnownAnswer.Checked.i64())
            if compared:
                NumberMaps::put(&cases.compared, number, place.number)
                null
            else:
                place

        def known_answers(cases: mutable HeldCases&, keys: view[i64], answers: mutable view[ValueNumber?]) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            cases.compared <- NumberMaps::empty()
            for place, key in keys.enumerate() |cases, answers|:
                answers[place] <- try known_answer(cases, key)

        def keep_answer(cases: HeldCases&, number: i64, answer: ValueNumber) -> void error[NumberingError] can[Abort.Panic]:
            key: py::Object = try PythonCalls::listed(cases.keys, number)
            return if Py_IsNone(key) != 0
            arguments: py::Object[3] = [key, try value(cases, answer), try compared_with(cases, number)]
            defer block:
                Py_DecRef(arguments[2])
            Py_DecRef(try PythonCalls::applied((try held(cases, CasesHeld.Keep)), arguments[:]))

        # The known answer to compare with, alone in a list, or an empty list.
        def compared_with(cases: HeldCases&, number: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = try new_list()
            _ =
                place: i64 = NumberMaps::found(&cases.compared, number, Unread.number)
                raise NumberingError.Raised if place != Unread.number and PyList_Append(made, try value(cases, ValueNumber{number: place})) != 0
            made

        def keep_answers(cases: HeldCases&, keys: view[i64], answers: view[ValueNumber?]) -> void error[NumberingError] can[Abort.Panic]:
            for place, key in keys.enumerate():
                answer: ValueNumber = get (answers[place]) else return
                try keep_answer(cases, key, answer)

        def charge(cases: HeldCases&, expert: py::Object, table: CaseTable, row: i64, owner: i64, matters: AnswerDemand, answer: ValueNumber) -> void error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try row_of(cases, table, row)
            defer block:
                Py_DecRef(inputs)
            arguments: py::Object[5] = [try ledger(cases, owner), expert, try value(cases, answer), try spoken(cases, matters), inputs]
            Py_DecRef(try PythonCalls::applied((try held(cases, CasesHeld.Charge)), arguments[:]))

        def charge_all(cases: HeldCases&, expert: ExpertNumber, table: CaseTable, owners: view[i64], matters: view[AnswerDemand], answers: view[ValueNumber]) -> void error[NumberingError] can[Abort.Panic]:
            return if Py_IsNone(cases.ledgers) != 0
            asked: py::Object = try PythonCalls::listed(cases.experts, expert.number)
            for row in 0..<table.count:
                try charge(cases, asked, table, row, owners[row], matters[row], answers[row])

        handler static ObjectAnswers(cases: mutable HeldCases&) for CaseFollowing:
            def alike(expert: ExpertNumber, table: CaseTable, keys: mutable view[i64]) -> bool:
                return false if has_raised() or Py_IsNone(cases.keys) != 0
                catch key_numbers(cases, expert, table, keys):
                    _: true
                    error _: false

            def asking(expert: ExpertNumber, owners: view[i64]) -> void:
                cases.owners <- owners.clone()

            def kept(expert: ExpertNumber, keys: view[i64], answers: mutable view[ValueNumber?]) -> void:
                return if has_raised()
                catch known_answers(cases, keys, answers):
                    _: pass
                    error _: pass

            def keep(expert: ExpertNumber, keys: view[i64], answers: view[ValueNumber?]) -> void:
                return if has_raised()
                catch keep_answers(cases, keys, answers):
                    _: pass
                    error _: pass

            def answered(expert: ExpertNumber, table: CaseTable, owners: view[i64], matters: view[AnswerDemand], answers: view[ValueNumber]) -> void:
                return if has_raised()
                catch charge_all(cases, expert, table, owners, matters, answers):
                    _: pass
                    error _: pass

        def run(cases: mutable HeldCases&, plan: KernelPlan&, experts: CaseExperts&, types: darray[i64], table: CaseTable, wanted: CaseDemand) -> darray[Kernels::HostedAnswer?] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            can MessageHost with ObjectMessages(cases):
                can CaseHost with ObjectExperts(cases):
                    can CaseFollowing with ObjectAnswers(cases):
                        can CaseDemands with ObjectDemands(cases):
                            return PlanCases::together(plan, experts, types, table, wanted, Allowance{}) can Global{Read,Write}

        # A plan of experts that are none themselves.
        def plan_of(nodes: view[i64], links: view[i64], experts: i64, root: i64) -> KernelPlan can[Memory.Allocate]:
            KernelPlan{
                table: RunTable{nodes: nodes.clone(), links: links.clone(), slots: SlotInputs{types: Rows::empty(), first: []}, experts: [ExpertNumber{number: number} for number in 0..<experts], inside: [-1 for _ in 0..<experts], questions: [], answers: []},
                own: PlanSize{nodes: 0, links: 0, slots: 0, experts: 0}, root: root, within: [], answers: [], open: [], exceeding: [], around: []}

        # Admits the experts in their order, and says of each whether it declares what it reads.
        def admitted(caller: py::Object, experts: py::Object) -> darray[bool] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            [try is_admitted(caller, try PythonCalls::listed(experts, number)) for number in 0..<PyList_Size(experts).i64()]

        def is_admitted(caller: py::Object, expert: py::Object) -> bool error[NumberingError]:
            answer: py::Object = get PyObject_CallOneArg((try PythonValues::item(caller, CasesHeld.Admitted.i64().isize())), expert) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        # The answers of all cases, or none at all where one of them has none.
        def answers_of(cases: HeldCases&, found: view[Kernels::HostedAnswer?]) -> py::Object error[NumberingError]:
            made: py::Object = try new_list()
            for answer in found:
                return try new_list() if answer == null
                raise NumberingError.Raised if PyList_Append(made, try value(cases, (get answer else raise NumberingError.Raised).message)) != 0
            made

    public:
        # What a plan answers in each case, in a list that is empty where one of them lacks an input. `values` has None
        # and then the inputs of all cases, end to end; the run adds what the experts say.
        def answers(caller: py::Object, nodes: view[i64], links: view[i64], root: i64, experts: py::Object, types: view[i64], values: py::Object, count: i64, wanted: py::Object, cached: bool, ledgers: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            holder: py::Object = try new_list()
            defer block:
                Py_DecRef(holder)
            cases: mutable HeldCases = try opened(caller, experts, ledgers, values, cached, holder)
            demand: AnswerDemand = try understood(&cases, wanted)
            inputs: darray[ValueNumber] = [ValueNumber{number: 1 + at} for at in 0..<count * types.len.i64()]
            plan: KernelPlan = plan_of(nodes, links, cases.declares.count.i64(), root)
            settings: CaseExperts = CaseExperts{costs: [0.0 for _ in cases.declares], allowed: [Allowance{} for _ in cases.declares], passes: [false for _ in cases.declares], followed: true, unread: Unread}
            found: darray[Kernels::HostedAnswer?] = |cases|
                run(&cases, &plan, &settings, types.clone(), CaseTable{values: inputs[:], arity: types.len.i64(), count: count}, CaseDemand{read: demand, matters: demand}) can Global{Read,Write}
            raise NumberingError.Raised if has_raised()
            try answers_of(&cases, found[:])

    private:
        # What a run holds. Its lists live as long as `holder`.
        def opened(caller: py::Object, experts: py::Object, ledgers: py::Object, values: py::Object, cached: bool, holder: py::Object) -> HeldCases error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            none: py::Object = try PythonValues::item(caller, CasesHeld.None.i64().isize())
            sequence, demands, numbers = (try list_in(holder), try list_in(holder), try numbers_in(holder))
            raise NumberingError.Raised if PyList_Append(sequence, none) != 0
            _ = try PythonCalls::numbered(none, numbers, demands)
            _ = try PythonCalls::numbered((try PythonValues::item(caller, CasesHeld.Nothing.i64().isize())), numbers, demands)
            HeldCases{
                caller: caller, experts: experts, ledgers: ledgers, values: values, opened: sequence, demands: demands, demand_numbers: numbers,
                keys: (try list_in(holder)) if cached else none, key_numbers: try numbers_in(holder),
                owners: [], declares: try admitted(caller, experts), compared: NumberMaps::empty()}

        # A list that lives as long as another.
        def list_in(holder: py::Object) -> py::Object error[NumberingError]:
            made: py::Object = try new_list()
            try PythonCalls::append_new(holder, made)
            made

        def numbers_in(holder: py::Object) -> py::Object error[NumberingError]:
            made: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(holder, made)
            made
