"""
Programs of the slotted runner (graphs/slots.elisa.inc of the episodes kernel, THEORY §20.27), from a plan whose parts whoever
has it tells.

Body 0 is the route over what the request gives. Each slot of an application opens a later body over the slot's own
inputs. A body's codes are its arguments' codes, then the call, then the bodies filling the call's slots; the bodies are
numbered in the order they are met. An input is written as -1 less its place, and a call as its number.
"""
include "./types.elisa.inc"

# A plan and the values that it runs from: how many they are, and what its caller knows them by. The caller numbers both.
struct ScopedPlan:
    plan: i64
    given: i64
    count: i64

enum PlanPart:
    # One of the values that the plan runs from, by its place.
    Given(place: i64)
    # A call, with the plans of its arguments, which run from the same values, and those that fill its slots.
    Call(number: i64, arguments: darray[i64], fillings: darray[ScopedPlan])

effect PlanParts:
    # What a plan is where it runs from these values.
    def part(plan: i64, given: i64) -> PlanPart error[PlannerError]

module SlotPrograms:
    private:
        # The bodies of a program: what each runs, and where its codes end.
        struct ProgramBodies:
            runs: mutable darray[ScopedPlan]
            limits: mutable darray[i64]
            codes: mutable darray[i64]

        # What is left to write: a plan with all it is made of, or a call whose arguments are written.
        enum Emission:
            Visit(plan: i64)
            Call(number: i64, fillings: darray[ScopedPlan])

        # Writes a call, and opens a body for each of its slots.
        def called(bodies: mutable ProgramBodies&, number: i64, fillings: view[ScopedPlan]) -> void can[Memory.Allocate, Abort.Panic]:
            bodies.codes.push(number)
            for filling in fillings |bodies|:
                bodies.codes.push(bodies.runs.count.i64())
                bodies.runs.push(filling)

        # Writes the codes of a body.
        def written(bodies: mutable ProgramBodies&, body: usize, most: i64) -> void error[PlannerError] can[PlanParts, Memory.Allocate, Abort.Panic]:
            pending: mutable darray[Emission] = [Emission.Visit(bodies.runs[body].plan)]
            while pending.count > 0 |bodies, pending|:
                raise PlannerError.Exceeded if bodies.codes.count.i64() > most
                match pending.pop():
                    Emission.Visit(plan):
                        match try PlanParts.part(plan, bodies.runs[body].given):
                            PlanPart.Given(place): bodies.codes.push(-1 - place)
                            PlanPart.Call(number, arguments, fillings):
                                pending <- pending.push(Emission.Call(number, fillings))
                                for back in 1..=arguments.count |pending|:
                                    pending <- pending.push(Emission.Visit(arguments[arguments.count - back]))
                    Emission.Call(number, fillings): called(bodies, number, fillings[:])

        # The program's words: how many values the request gives, three zeros, the count of bodies, where each one's codes end
        # and how many inputs it has, and the codes.
        def framed(bodies: ProgramBodies&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] =
                for body, limit in bodies.limits.enumerate() |words: darray[i64] = [bodies.runs[0].count, 0, 0, 0, bodies.runs.count.i64()]| -> words:
                    words.extend([limit, bodies.runs[body].count][:])
            words.extend(bodies.codes[:])
            words

    public:
        # The program of a plan, whose bodies have hardly more than `most` codes together.
        def of(plan: ScopedPlan, most: i64) -> darray[i64] error[PlannerError] can[PlanParts, Memory.Allocate, Abort.Panic]:
            while bodies.limits.count < bodies.runs.count |bodies: ProgramBodies = ProgramBodies{runs: [plan], limits: [], codes: []}| -> framed(&bodies):
                try written(&bodies, bodies.limits.count, most)
                bodies.limits.push(bodies.codes.count.i64())
