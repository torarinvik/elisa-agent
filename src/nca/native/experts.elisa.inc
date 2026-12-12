# Version 1 borrows the three byte spans for a single synchronous call.
# Handles stay loaded for the whole episode and never cross the host boundary.
@link_name("dlopen")
extern open_library(path: cstr, mode: i32) -> void&?
@link_name("dlsym")
extern lookup_symbol(library: void&, name: cstr) -> void&?
@link_name("dlclose")
extern close_library(library: void&) -> i32

error EpisodeError:
    InvalidContract
    InvalidObservation
    Unavailable
    InvalidResponse
    ReleaseFailed

struct Expert:
    library: cstr
    input_type: sview
    output_type: sview
    cost: i64

struct Episode:
    input_type: sview
    output_type: sview
    budget: i64
    confidence: f64
    capacity: i64

struct Outcome:
    spent: i64
    attempts: i64
    accepted: i64

module Native:
    private:
        enum Failure:
            None
            Unavailable
            InvalidResponse

        struct Loaded:
            handle: void&
            step: void&

        def load(path: cstr) -> Loaded?:
            if open_library(path, 2) is handle:
                if lookup_symbol(handle, "nca_step_v1") is step:
                    return Loaded{handle: handle, step: step}
                _ = close_library(handle)
            null

        def reliability(confirmed: i64, paid: f64) -> f64:
            (paid + 1.0) / (confirmed.f64() + 1.0)

        def applicable(expert: Expert, episode: Episode) -> bool:
            expert.input_type == episode.input_type and expert.output_type == episode.output_type

        def select_expert(experts: darray[Expert]&, confirmed: view[i64], paid: view[f64], episode: Episode, remaining: i64) -> i64 can[Abort.Panic]:
            requires remaining >= 0
            for expert in experts |position: mutable i64 = 0, selected: mutable i64 = -1, best: mutable f64 = -1.0| -> selected:
                if applicable(expert, episode) and expert.cost <= remaining:
                    score: f64 = reliability(confirmed[position], paid[position]) / expert.cost.f64()
                    if score > best:
                        selected <- position
                        best <- score
                position <- position + 1

    public:
        def run(experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if episode.budget < 0 or episode.capacity <= 0
            raise EpisodeError.InvalidContract if not (episode.confidence >= 0.0 and episode.confidence <= 1.0)
            raise EpisodeError.InvalidContract if episode.input_type == "" or episode.output_type == ""
            raise EpisodeError.InvalidObservation if observations.count != 0 and ends.len != 0
            # End offsets delimit nonempty adjacent spans. Validate all spans before
            # loading any expert or deriving pointers into borrowed storage.
            raise EpisodeError.InvalidObservation if ends.len == 0 and payload.len != 0
            raise EpisodeError.InvalidObservation if ends.len > 0 and ends[ends.len - 1] != payload.len.i64()
            for stop in ends |start: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= start or stop.usize() > payload.len
                start <- stop
            raise EpisodeError.InvalidObservation if feedback.len > output.len / episode.capacity.usize()
            raise EpisodeError.InvalidObservation if feedback.len != observations.count + ends.len or choices.len != feedback.len or lengths.len != feedback.len
            for observation in observations:
                raise EpisodeError.InvalidObservation if observation.count == 0
            for reward in feedback:
                raise EpisodeError.InvalidObservation if not (reward == -1.0 or (reward >= 0.0 and reward <= 1.0))
            raise EpisodeError.InvalidContract if confirmed.len != experts.count or paid.len != experts.count
            for expert in experts:
                raise EpisodeError.InvalidContract if expert.cost <= 0 or expert.input_type == "" or expert.output_type == ""
            for index in 0..<confirmed.len:
                raise EpisodeError.InvalidContract if confirmed[index] < 0 or confirmed[index] > 9007199254740991 - feedback.len.i64()
                raise EpisodeError.InvalidContract if not (paid[index] >= 0.0 and paid[index] <= confirmed[index].f64())
            # Publish evidence only after the whole episode succeeds. Output buffers
            # are scratch until then. Keep integer counts exact in the f64 posterior.
            counts: mutable darray[i64] = [count for count in confirmed]
            rewards: mutable darray[f64] = [reward for reward in paid]
            outcome =
                spent, attempts, accepted, failed, released =
                    loaded: mutable darray[Loaded?] = [null for _ in 0..<experts.count]
                    spent, attempts, accepted, failed =
                        for position in 0..<feedback.len |counts, rewards, loaded, lengths, choices, output, previous: mutable usize = 0, previous_length: mutable usize = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failed: mutable Failure = Failure.None| -> (spent, attempts, accepted, failed):
                            lengths[position] <- 0
                            choices[position] <- -1
                            selected: i64 = select_expert(experts, counts[0:counts.count], rewards[0:rewards.count], episode, episode.budget - spent)
                            continue if selected < 0
                            index: usize = selected.usize()
                            if loaded[index] == null:
                                loaded[index] <- load(experts[index].library)
                            if loaded[index] is expert:
                                offset: usize = position * episode.capacity.usize()
                                chance: mutable f64 = 0.0
                                message: view[u8] =
                                    if ends.len > 0:
                                        start: usize = ends[position - 1].usize() if position > 0 else 0
                                        payload[start:ends[position].usize()]
                                    else:
                                        observations[position][0:observations[position].count]
                                length: i64 = expert.step.call_as[fn(u8&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](&message[0], message.len, &output[previous], previous_length, &output[offset], episode.capacity.usize(), &chance) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                                if length < 0 or length > episode.capacity or not (chance >= 0.0 and chance <= 1.0):
                                    failed <- Failure.InvalidResponse
                                    break
                                spent <- spent + experts[index].cost
                                attempts <- attempts + 1
                                choices[position] <- selected
                                if length > 0 and reliability(counts[index], rewards[index]) * chance >= episode.confidence:
                                    lengths[position] <- length
                                    previous <- offset
                                    previous_length <- length.usize()
                                    accepted <- accepted + 1
                                    if feedback[position] >= 0.0:
                                        counts[index] <- counts[index] + 1
                                        rewards[index] <- rewards[index] + feedback[position]
                            else:
                                failed <- Failure.Unavailable
                                break
                    for entry in loaded |ok: mutable bool = true| -> (spent, attempts, accepted, failed, ok):
                        if entry is expert:
                            ok <- false if close_library(expert.handle) != 0
                raise EpisodeError.Unavailable if failed == Failure.Unavailable
                raise EpisodeError.InvalidResponse if failed == Failure.InvalidResponse
                raise EpisodeError.ReleaseFailed if not released
                Outcome{spent: spent, attempts: attempts, accepted: accepted}
            for index in 0..<experts.count |confirmed, paid|:
                confirmed[index] <- counts[index]
                paid[index] <- rewards[index]
            outcome
