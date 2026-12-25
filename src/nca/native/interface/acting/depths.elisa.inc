"""
The C interface of how far to look ahead in each context, learned over calls (THEORY §89.5). Depths come in ascending order,
each with what looking to it costs. Contexts are numbers from 0 on, a new one at most one past those met.

`depths_choose` gives the depth to look to now and counts the choice. After a look to the deepest, `depths_judge` takes in
the best value found and the value of the choice that each depth would have made, negative infinity where it is not known.
`depths_resume` takes over what was learned of a context before, and `depths_read` reads it: how many choices were made and
the loss of each depth, -1 where there is none.
"""
include "../../public/planning/learned_depths.elisa"

module DepthsInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def status(reason: HorizonError) -> i32:
            match reason:
                HorizonError.InvalidModel: 290
                HorizonError.InvalidEpisode: 291
                HorizonError.CounterExhausted: 292

    public:
        def open(depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch LearningDepths::opened(depths, costs, DepthRule{rate: rate, settle: settle, check: check}):
                made: Handles::settled[LearnedDepths](move made, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[LearnedDepths](handle)

        def choose(handle: uintptr, context: i64, depth: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or depth.len != 1
            depth[0] <- catch LearningDepths::chosen(Handles::at[LearnedDepths](handle), context):
                chosen: chosen
                error reason: return status(reason)
            Success

        def judge(handle: uintptr, context: i64, best: f64, values: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch LearningDepths::judged(Handles::at[LearnedDepths](handle), context, best, values):
                _: Success
                error reason: status(reason)

        def resume(handle: uintptr, context: i64, made: i64, losses: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch LearningDepths::resumed(Handles::at[LearnedDepths](handle), context, made, losses):
                _: Success
                error reason: status(reason)

        def read(handle: uintptr, context: i64, made: mutable view[i64], losses: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or made.len != 1
            found: DepthRecord = catch LearningDepths::state(Handles::at[LearnedDepths](handle), context):
                record: record
                error reason: return status(reason)
            return status(HorizonError.InvalidEpisode) if losses.len != found.losses.count
            made[0] <- found.made
            losses[:] <- found.losses
            Success

export fn elisa_agent_depths_open(depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64, handle: mutable view[uintptr]) -> i32 = DepthsInterface::open
export fn elisa_agent_depths_close(handle: uintptr) -> void = DepthsInterface::close
export fn elisa_agent_depths_choose(handle: uintptr, context: i64, depth: mutable view[i64]) -> i32 = DepthsInterface::choose
export fn elisa_agent_depths_judge(handle: uintptr, context: i64, best: f64, values: view[f64]) -> i32 = DepthsInterface::judge
export fn elisa_agent_depths_resume(handle: uintptr, context: i64, made: i64, losses: view[f64]) -> i32 = DepthsInterface::resume
export fn elisa_agent_depths_read(handle: uintptr, context: i64, made: mutable view[i64], losses: mutable view[f64]) -> i32 = DepthsInterface::read
