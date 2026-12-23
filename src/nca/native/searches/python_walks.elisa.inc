"""Walks through what a witness of a Python caller suggests, a step at a time, with its questions answered on the way."""
include "./python_suggestions.elisa.inc"

module PythonWalks:
    private:
        def held(caller: py::Object, place: WalkingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def kept(slots: py::Object, place: PassageHeld) -> py::Object error[NumberingError]:
            try PythonCalls::listed(slots, place.i64())

        # Keeps a value, which the list then has alone.
        def keep(slots: py::Object, place: PassageHeld, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyList_SetItem(slots, place.i64().isize(), value) != 0

        def forget(caller: py::Object, slots: py::Object, place: PassageHeld) -> void error[NumberingError]:
            nothing: py::Object = try held(caller, WalkingHeld.Nothing)
            Py_IncRef(nothing)
            try keep(slots, place, nothing)

        def same_part(first: py::Object, second: py::Object, name: cstr) -> bool error[NumberingError]:
            one: py::Object = try PythonCalls::part(first, name)
            defer block:
                Py_DecRef(one)
            try PythonSuggestions::equals(second, name, one)

        # Whether the expert of the request is an instance of the contract declared. `texts` has both as the planner reads them.
        def fits(caller: py::Object, declared: view[u8], wanted: view[u8]) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            expert: py::Object = try PythonCalls::part((try held(caller, WalkingHeld.Request)), "expert")
            defer block:
                Py_DecRef(expert)
            return false if not try same_part((try held(caller, WalkingHeld.Declared)), expert, "relevant")
            catch SearchContracts::is_instance(declared, wanted):
                told: told
                error _: false

        # Has the caller answer a question, a step at a time.
        def ask(caller: py::Object, slots: py::Object, question: py::Object) -> void error[NumberingError]:
            asking: py::Object = try PythonCalls::part((try held(caller, WalkingHeld.Queries)), "ask_steps")
            defer block:
                Py_DecRef(asking)
            target: py::Object = try PythonCalls::part((try held(caller, WalkingHeld.Request)), "target")
            defer block:
                Py_DecRef(target)
            try keep(slots, PassageHeld.Answering, (try PythonCalls::called(asking, question, target)))

        # Goes on with the answering of a question, and tells whether that is done.
        def answered(passage: mutable WitnessPassage&, caller: py::Object, slots: py::Object) -> bool error[NumberingError] can[Unsafe.PointerCast]:
            _ =
                nothing: py::Object = try held(caller, WalkingHeld.Nothing)
                return false if not try PythonSuggestions::returned((try kept(slots, PassageHeld.Answering)), nothing, slots, PassageHeld.Sent.i64())
            passage.sending <- true
            passage.refused <- Py_IsNone(try kept(slots, PassageHeld.Sent)) != 0
            try forget(caller, slots, PassageHeld.Answering)
            true

        # Notes a question that the witness asked. Without an account it is refused, and after a refusal the walk ends.
        def questioned(passage: mutable WitnessPassage&, caller: py::Object, slots: py::Object, question: py::Object) -> void error[NumberingError]:
            if passage.refused:
                passage.ended <- true
                return
            if Py_IsNone(try held(caller, WalkingHeld.Queries)) != 0:
                try forget(caller, slots, PassageHeld.Sent)
                passage.sending <- true
                passage.refused <- true
                return
            try ask(caller, slots, question)

        # The next step of the witness, or what ends the walk.
        def advanced(passage: mutable WitnessPassage&, caller: py::Object, kinds: py::Object, slots: py::Object) -> WitnessStep error[NumberingError]:
            sent: py::Object? = (try kept(slots, PassageHeld.Sent)) if passage.sending else null
            passage.sending <- false
            step: py::Object = get (try PythonSuggestions::advanced(kinds, (try kept(slots, PassageHeld.Steps)), sent)) else return WitnessStep.Ended
            try keep(slots, PassageHeld.Given, step)
            try PythonSuggestions::kind_of(kinds, step, (try held(caller, WalkingHeld.Request)))

        def begin(passage: mutable WitnessPassage&, caller: py::Object, kinds: py::Object, declared: view[u8], wanted: view[u8], slots: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            passage.begun <- true
            if not try fits(caller, declared, wanted):
                try PythonSuggestions::refused(kinds, SuggestingHeld.Foreign)
            _ =
                resolve: py::Object = try held(caller, WalkingHeld.Resolve)
                name: py::Object = try held(caller, WalkingHeld.Name)
                request: py::Object = try held(caller, WalkingHeld.Request)
                try keep(slots, PassageHeld.Steps, (try PythonSuggestions::begun(resolve, name, request)))

        # Goes on until there is something to tell: a suggestion, that something was done, or the end.
        def told(passage: mutable WitnessPassage&, caller: py::Object, kinds: py::Object, slots: py::Object) -> WitnessStep error[NumberingError] can[Unsafe.PointerCast]:
            while true |passage, step: WitnessStep = WitnessStep.Asked| -> step:
                if Py_IsNone(try kept(slots, PassageHeld.Answering)) == 0:
                    return WitnessStep.Progressed if not try answered(passage, caller, slots)
                step <- try advanced(passage, caller, kinds, slots)
                break if step != WitnessStep.Asked
                try questioned(passage, caller, slots, (try kept(slots, PassageHeld.Given)))
                return WitnessStep.Ended if passage.ended
                return WitnessStep.Progressed if passage.refused

    public:
        def opened() -> WitnessPassage:
            WitnessPassage{begun: false, ended: false, sending: false, refused: false}

        # What the witness does next. After an end or an error the walk has ended.
        def stepped(passage: mutable WitnessPassage&, caller: py::Object, kinds: py::Object, declared: view[u8], wanted: view[u8], slots: py::Object) -> WitnessStep error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return WitnessStep.Ended if passage.ended
            passage.ended <- true
            if not passage.begun:
                try begin(passage, caller, kinds, declared, wanted, slots)
            passage.ended <- false
            catch told(passage, caller, kinds, slots):
                step:
                    passage.ended <- step == WitnessStep.Ended
                    step
                error reason:
                    passage.ended <- true
                    raise reason

        # The next suggestion, or None for a step that is none, which with `quiet` is left out. `ending` is given at the end.
        # Python takes a reference to what it is given.
        def next(passage: mutable WitnessPassage&, caller: py::Object, kinds: py::Object, declared: view[u8], wanted: view[u8], quiet: bool, slots: py::Object, ending: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            step: WitnessStep =
                while true |passage, step: WitnessStep = WitnessStep.Progressed| -> step:
                    step <- try stepped(passage, caller, kinds, declared, wanted, slots)
                    break if step != WitnessStep.Progressed or not quiet
            match step:
                WitnessStep.Suggested: try kept(slots, PassageHeld.Given)
                WitnessStep.Progressed: try held(caller, WalkingHeld.Nothing)
                _: ending
