"""
The C interface of the policies of refining (THEORY §17.6, §22.4, `policies/`).

`stopping_open` learns when to stop from `ends.len` runs of refining. Run r has the states up to `ends[r]` in `states`, says
in `answered[r]` with 1 or 0 whether it answered, and cost `costs[r]`. A state is stopped at where the runs that came
through one like it and answered are fewer than `weight` times what they still spent. States are alike by the decimal
logarithm of the bound over the target in steps of `width`, and with `by_charge` also by the share that the items which can
still climb have in the bound. `stopping_stops` says 1 to stop at a state and 0 to go on.

`refining_next` gives the first item with the most charge for the cost of its next step.

`policies_declare` tests policies in `order` by their audits and says how many are declared safe before the first that is
not: with a chance of at least 1 - `level` all of these are wrong on at most `tolerance` of what they answer. The order is
fixed without these audits; `policies_order` gives one by others, the surest first.
"""
include "../handles.elisa.inc"
include "../../policies/certifying.elisa.inc"

struct ElisaAgentRefiningState layout(c):
    bound: f64
    open_charge: f64
    cost: f64

struct ElisaAgentStoppingWay layout(c):
    target: f64
    weight: f64
    width: f64
    by_charge: u32

struct ElisaAgentAudit layout(c):
    answered: i64
    wrong: i64

module PolicyInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200

        def state_of(state: ElisaAgentRefiningState) -> RefiningState:
            RefiningState{bound: state.bound, open_charge: state.open_charge, cost: state.cost}

        def audits_of(audits: view[ElisaAgentAudit]) -> darray[Audit] can[Memory.Allocate, Abort.Panic]:
            [Audit{answered: audit.answered, wrong: audit.wrong} for audit in audits]

    public:
        def open(way: ElisaAgentStoppingWay&, states: view[ElisaAgentRefiningState], ends: view[i64], answered: view[f64], costs: view[f64], rule: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rule.len != 1
            held: darray[RefiningState] = [state_of(state) for state in states]
            catch Stopping::fitted(StoppingWay{target: way.target, weight: way.weight, width: way.width, by_charge: way.by_charge != 0}, held[:], ends, answered, costs):
                made: Handles::settled[StoppingRule](move made, rule)
                error _: Malformed

        def stops(rule: uintptr, state: ElisaAgentRefiningState&) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return 0 if rule == 0
            1 if Stopping::stops(Handles::at[StoppingRule](rule), RefiningState{bound: state.bound, open_charge: state.open_charge, cost: state.cost}) else 0

        def close(rule: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[StoppingRule](rule)

        def next(charges: view[f64], costs: view[f64], item: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if item.len != 1
            catch RefiningOrder::chosen(charges, costs):
                chosen:
                    item[0] <- chosen
                    Success
                error _: Malformed

        def declare(audits: view[ElisaAgentAudit], order: view[i64], level: f64, tolerance: f64, safe: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if safe.len != 1
            held: darray[Audit] = audits_of(audits)
            catch Certifying::declared(held[:], order, level, tolerance):
                count:
                    safe[0] <- count
                    Success
                error _: Malformed

        def order(audits: view[ElisaAgentAudit], level: f64, order: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if order.len != audits.len
            held: darray[Audit] = audits_of(audits)
            catch Certifying::ordered(held[:], level):
                places:
                    for at, place in places.enumerate() |order| -> Success:
                        order[at] <- place
                error _: Malformed

export fn elisa_agent_stopping_open(way: ElisaAgentStoppingWay&, states: view[ElisaAgentRefiningState], ends: view[i64], answered: view[f64], costs: view[f64], rule: mutable view[uintptr]) -> i32 = PolicyInterface::open
export fn elisa_agent_stopping_stops(rule: uintptr, state: ElisaAgentRefiningState&) -> i32 = PolicyInterface::stops
export fn elisa_agent_stopping_close(rule: uintptr) -> void = PolicyInterface::close
export fn elisa_agent_refining_next(charges: view[f64], costs: view[f64], item: mutable view[i64]) -> i32 = PolicyInterface::next
export fn elisa_agent_policies_declare(audits: view[ElisaAgentAudit], order: view[i64], level: f64, tolerance: f64, safe: mutable view[i64]) -> i32 = PolicyInterface::declare
export fn elisa_agent_policies_order(audits: view[ElisaAgentAudit], level: f64, order: mutable view[i64]) -> i32 = PolicyInterface::order
