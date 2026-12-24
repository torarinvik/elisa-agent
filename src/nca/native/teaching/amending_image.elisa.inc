"""
Machines whose parts are amended, as bytes: the episodes, and of each machine the episodes it was shown, its helpers, its moves and its
answers.
"""
include "./amending.elisa.inc"
include "../learning/learner_bytes.elisa.inc"

module AmendedImages:
    private:
        # "AMENDED" with the format's number.
        const Format: i64 = 0x014445444E454D41

        # A list of numbers that is read from a place on, which then moves.
        def numbers(body: view[u8], place: mutable usize&) -> darray[i64] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerBytes::numbers_at(body, place)

        def read_episode(machines: mutable AmendedMachines&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            seen: darray[i64] = try numbers(body, place)
            right: darray[i64] = try numbers(body, place)
            catch Amending::add_episode(machines, seen[:], right[:]):
                _: pass
                error _: raise SavedLearnerError.Damaged

        def read_machine(machines: mutable AmendedMachines&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            episodes: darray[i64] = try numbers(body, place)
            helpers: darray[i64] = try numbers(body, place)
            moves: darray[i64] = try numbers(body, place)
            answers: darray[i64] = try numbers(body, place)
            catch Amending::add_given(machines, episodes[:], helpers[:], moves[:], answers[:]):
                _: pass
                error _: raise SavedLearnerError.Damaged

        # Reads all and gives where it ends.
        def read_all(machines: mutable AmendedMachines&, body: view[u8]) -> usize error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            place: mutable usize = 0
            _ = |machines, place|
                raise SavedLearnerError.Damaged if (try LearnerBytes::number_at(body, &place)) != Format
                for _ in 0..<try LearnerBytes::number_at(body, &place) |machines, place|:
                    try read_episode(machines, body, &place)
                for _ in 0..<try LearnerBytes::number_at(body, &place) |machines, place|:
                    try read_machine(machines, body, &place)
            place

        def with_episodes(output: mutable darray[u8], episodes: ShownEpisodes&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for episode in 0..<episodes.seen.ends.count.i64() |body: darray[u8] = LearnerBytes::with_number(output, episodes.seen.ends.count.i64())| -> body:
                body <- LearnerBytes::with_numbers(body, Rows::row(&episodes.seen, episode))
                body <- LearnerBytes::with_numbers(body, episodes.right[Rows::start(&episodes.seen, episode):episodes.seen.ends[episode]])

    public:
        def written(machines: AmendedMachines&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            body: darray[u8] =
                shown: mutable darray[u8] = with_episodes(LearnerBytes::with_number([], Format), &machines.episodes)
                for machine in 0..<machines.shown.count.i64() |body: darray[u8] = LearnerBytes::with_number(shown, machines.shown.count.i64())| -> body:
                    body <- LearnerBytes::with_numbers(body, Amending::shown(machines, machine)[:])
                    for rows in [&machines.helpers, &machines.moves, &machines.answers] |body|:
                        body <- LearnerBytes::with_numbers(body, Rows::row(rows, machine))
            LearnerBytes::sealed(body)

        def read(image: view[u8]) -> AmendedMachines error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            machines: mutable AmendedMachines = Amending::opened()
            _ = |machines|
                stop: usize = try read_all(&machines, LearnerBytes::body(image))
                raise SavedLearnerError.Damaged if stop != LearnerBytes::body(image).len
            move machines
