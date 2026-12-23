"""
Repairs of a planner's library for hosts (`planner/repairs.elisa.inc`). `repair_open` begins one for a request, and
`repair_next` writes what it says: in `step` its kind, the plan or -1, how many contracts there are and how many words. The
kinds are

    0  a route, whose nodes `words` has as from `planner_route`,
    1  an expert is wanted: get it, add it to the planner and call `repair_supplied`, or call `repair_refused`,
    2  contracts are to be ranked: call `repair_ranked` with what each is worth,
    3  a medium is to be founded: add experts from the goal to a type of your own and back, and call `repair_founded`,
    4  there is no route to be had.

Contracts are written as from `planner_gaps`. Too few words lose nothing: the same is said again. `limits` are how many
experts may be asked for, how many may be missing at once and how many inputs one may have. With `founding` nonzero a medium
may be founded, which the types on the lines of `types` are joined to, unless a type on those of `media` leads to the
goal. The planner must be the same all along, and requests of it in between are allowed.
"""
include "../../planner/repairs.elisa.inc"
include "../../planner/witnesses.elisa.inc"

extern calloc(count: usize, size: usize) -> uintptr

struct RepairRequest:
    goal: Goal
    types: darray[i64]
    media: darray[i64]

# A repair and what it said last, until the host has taken it.
struct HostRepair:
    memory: owned region
    repair: mutable Repair @memory
    said: mutable bool
    step: mutable i64[4]
    words: mutable darray[i64] @memory

module RepairInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20

        def refusal(reason: RepairError) -> i32:
            match reason:
                RepairError.Required: 305
                RepairError.Rank: 306
                RepairError.Another: 307
                RepairError.Unasked: 308

        def refusal_of_planner(reason: PlannerError) -> i32:
            match reason:
                PlannerError.Malformed: 100
                PlannerError.Open: 101
                PlannerError.Exceeded: 102
                PlannerError.Unknown: 103
                PlannerError.Price: 104
                PlannerError.Unsupported: 105
                PlannerError.Stopped: 309

        def at(handle: uintptr) -> mutable HostRepair& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable HostRepair&] can Unsafe.PointerCast

        def planner_at(handle: uintptr) -> mutable RoutePlanner& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable RoutePlanner&] can Unsafe.PointerCast

        def dropped(host: HostRepair) -> void can[Memory.Release]:
            destroy host

        def settled(repair: Repair, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(HostRepair))
                assert address != 0
                _ =
                    region memory(4096)
                    place: mutable HostRepair& = at(address)
                    place[0] <- HostRepair{memory: move memory, repair: repair.clone(), said: false, step: [], words: []}
                address
            Success

        def asked(planner: mutable RoutePlanner&, request: view[u8], required: view[i64], depth: i64, types: view[u8], media: view[u8]) -> RepairRequest error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            goal: Goal = try RoutePlans::requested(&planner.state, request, depth, required)
            joined: darray[i64] = try Witnesses::numbers(&planner.state.search.tables.types, types)
            known: darray[i64] = try Witnesses::numbers(&planner.state.search.tables.types, media)
            RepairRequest{goal: goal, types: joined, media: known}

        def contract_words(experts: view[MissingExpert]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for expert in experts |words: darray[i64] = []| -> words:
                words.push(expert.inputs.count.i64())
                words.extend(expert.inputs[:])
                words.push(expert.output)

        def says(host: mutable HostRepair&, kind: i64, plan: i64, contracts: usize, words: darray[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            host.said <- true
            host.step <- [kind, plan, contracts.i64(), words.count.i64()]
            host.words <- words.clone()

        def goes_on(planner: mutable RoutePlanner&, host: mutable HostRepair&) -> void error[PlannerError, RepairError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            step: RepairStep = try Repairs::next(planner, &host.repair)
            match step:
                RepairStep.Reached(plan):
                    plans: i64[1] = [plan]
                    says(host, 0, plan, 0, RoutePlans::described(&planner.state, plans[:]))
                RepairStep.Wanted(expert):
                    experts: darray[MissingExpert] = [expert]
                    says(host, 1, -1, 1, contract_words(experts[:]))
                RepairStep.Ranking:
                    experts: darray[MissingExpert] = Repairs::candidates(&host.repair)
                    says(host, 2, -1, experts.count, contract_words(experts[:]))
                RepairStep.Founding:
                    says(host, 3, -1, 0, [])
                RepairStep.Lost:
                    says(host, 4, -1, 0, [])

        # Writes what the repair said, which is taken once there was room for it.
        def told(host: mutable HostRepair&, step: mutable view[i64], words: mutable view[i64]) -> i32 can[Abort.Panic]:
            for place in 0..<4 |step|:
                step[place] <- host.step[place]
            return Small if host.words.count > words.len
            for place, word in host.words.enumerate() |words|:
                words[place] <- word
            host.said <- false
            Success

        def one_type(planner: mutable RoutePlanner&, text: view[u8]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            numbers: darray[i64] = try Witnesses::numbers(&planner.state.search.tables.types, text)
            raise PlannerError.Malformed if numbers.count != 1
            numbers[0]

        def answered(host: mutable HostRepair&, planner: RoutePlanner&) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try Repairs::supplied(planner, &host.repair)

        def turned_down(host: mutable HostRepair&) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try Repairs::refused(&host.repair)

        def weighed(host: mutable HostRepair&, worths: view[f64]) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try Repairs::ranked(&host.repair, worths)

        def joined_to(host: mutable HostRepair&, planner: RoutePlanner&, medium: i64) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try Repairs::founded(planner, &host.repair, medium)

    public:
        def open(planner: uintptr, request: view[u8], required: view[i64], depth: i64, limits: view[i64], ranked: u32, founding: u32, types: view[u8], media: view[u8], repair: mutable view[uintptr]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if planner == 0 or limits.len != 3 or repair.len != 1
            wanted: RepairRequest =
                catch asked(planner_at(planner), request, required, depth, types, media):
                    read: read
                    error reason: return refusal_of_planner(reason)
            catch Repairs::begun(wanted.goal, RepairLimits{attempts: limits[0], missing: limits[1], arity: limits[2], ranked: ranked != 0}, founding != 0, wanted.types[:], wanted.media[:]):
                started: settled(started, repair)
                error reason: refusal(reason)

        def close(repair: uintptr) -> void can[Memory.Release, Unsafe.PointerCast]:
            return if repair == 0
            dropped(move at(repair)[0])
            free(repair.cast[heap void&] can Unsafe.PointerCast)

        def next(planner: uintptr, repair: uintptr, step: mutable view[i64], words: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if planner == 0 or repair == 0 or step.len != 4
            return told(at(repair), step, words) if at(repair).said
            catch goes_on(planner_at(planner), at(repair)):
                _: told(at(repair), step, words)
                PlannerError.Malformed: refusal_of_planner(PlannerError.Malformed)
                PlannerError.Open: refusal_of_planner(PlannerError.Open)
                PlannerError.Exceeded: refusal_of_planner(PlannerError.Exceeded)
                PlannerError.Unknown: refusal_of_planner(PlannerError.Unknown)
                PlannerError.Price: refusal_of_planner(PlannerError.Price)
                PlannerError.Unsupported: refusal_of_planner(PlannerError.Unsupported)
                PlannerError.Stopped: refusal_of_planner(PlannerError.Stopped)
                RepairError.Required: refusal(RepairError.Required)
                RepairError.Rank: refusal(RepairError.Rank)
                RepairError.Another: refusal(RepairError.Another)
                RepairError.Unasked: refusal(RepairError.Unasked)

        def supplied(planner: uintptr, repair: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if planner == 0 or repair == 0
            catch answered(at(repair), planner_at(planner)):
                _: Success
                error reason: refusal(reason)

        def refused(repair: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if repair == 0
            catch turned_down(at(repair)):
                _: Success
                error reason: refusal(reason)

        def ranked(repair: uintptr, worths: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if repair == 0
            catch weighed(at(repair), worths):
                _: Success
                error reason: refusal(reason)

        def founded(planner: uintptr, repair: uintptr, hub: view[u8]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if planner == 0 or repair == 0
            medium: i64 =
                catch one_type(planner_at(planner), hub):
                    number: number
                    error reason: return refusal_of_planner(reason)
            catch joined_to(at(repair), planner_at(planner), medium):
                _: Success
                error reason: refusal(reason)

export fn elisa_agent_repair_open(planner: uintptr, request: view[u8], required: view[i64], depth: i64, limits: view[i64], ranked: u32, founding: u32, types: view[u8], media: view[u8], repair: mutable view[uintptr]) -> i32 = RepairInterface::open
export fn elisa_agent_repair_close(repair: uintptr) -> void = RepairInterface::close
export fn elisa_agent_repair_next(planner: uintptr, repair: uintptr, step: mutable view[i64], words: mutable view[i64]) -> i32 = RepairInterface::next
export fn elisa_agent_repair_supplied(planner: uintptr, repair: uintptr) -> i32 = RepairInterface::supplied
export fn elisa_agent_repair_refused(repair: uintptr) -> i32 = RepairInterface::refused
export fn elisa_agent_repair_ranked(repair: uintptr, worths: view[f64]) -> i32 = RepairInterface::ranked
export fn elisa_agent_repair_founded(planner: uintptr, repair: uintptr, hub: view[u8]) -> i32 = RepairInterface::founded
