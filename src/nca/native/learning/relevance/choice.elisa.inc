"""
Which of several actions to take, by the weight that judges each good and the weight that judges it bad,
two to an action: the one believed good by the widest majority, the first of equals, or failing any a guess
among those that no bad majority judges, or among all (THEORY §53 and §54).
"""

module RelevanceChoice:
    public:
        # A majority selects one index without a draw (return zero). Otherwise
        # return the number of eligible indices for the caller's random draw.
        def relevance_options(tallies: view[f64], options: mutable view[i64]) -> usize error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if options.len == 0 or tallies.len % 2 != 0 or tallies.len / 2 != options.len
            ranked = widest(tallies)
            if ranked < options.len:
                options[0] <- ranked.i64()
                0.usize()
            else:
                kept: usize =
                    for offer in 0..<options.len |options, count: usize = 0| -> count:
                        if eligible(tallies, offer):
                            options[count] <- offer.i64()
                            count <- count + 1
                if kept > 0:
                    kept
                else:
                    for offer in 0..<options.len |options| -> options.len:
                        options[offer] <- offer.i64()

        # One decision with a draw of its own, as an inquiring learner's in its first step.
        def seeded_choice(tallies: view[f64], seed: u64) -> usize error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if tallies.len == 0 or tallies.len % 2 != 0
            decision(tallies, seed)[0]

        # The action taken, and the state of the random source after it.
        def decision(tallies: view[f64], seed: u64) -> (selected: usize, following: u64) can[Abort.Panic]:
            ranked = widest(tallies)
            if ranked < tallies.len / 2:
                (ranked, seed)
            else:
                draw = mixed(seed)
                (guessed(draw, tallies), draw)

        # SplitMix64, the guesses' generator: a reference reproduces them from the seed.
        def mixed(state: u64) -> u64:
            shaken: u64 =
                stirred: u64 =
                    moved: u64 = state + 0x9E3779B97F4A7C15
                    (moved ^ (moved >> 30)) * 0xBF58476D1CE4E5B9
                (stirred ^ (stirred >> 27)) * 0x94D049BB133111EB
            shaken ^ (shaken >> 31)

    private:
        # The offer believed good by the widest majority, or the offer count if none is.
        def widest(tallies: view[f64]) -> usize can[Abort.Panic]:
            (offer if tallies[2 * offer] > tallies[2 * offer + 1] and (best >= tallies.len / 2 or tallies[2 * offer] - tallies[2 * offer + 1] > tallies[2 * best] - tallies[2 * best + 1]) else best for offer in 0..<tallies.len / 2 with best: usize = tallies.len / 2)

        def eligible(tallies: view[f64], offer: usize) -> bool can[Abort.Panic]:
            tallies[2 * offer + 1] <= tallies[2 * offer]

        # Draw one rank and locate it in offer order without materializing the candidates.
        def guessed(draw: u64, tallies: view[f64]) -> usize can[Abort.Panic]:
            offers = tallies.len / 2
            count: usize =
                (total + 1 if eligible(tallies, offer) else total for offer in 0..<offers with total: usize = 0)
            if count == 0 or count == offers:
                (draw % offers.u64()).usize()
            else:
                while rank > 0 or not eligible(tallies, offer) |offer: usize = 0, rank: usize = (draw % count.u64()).usize()| -> offer:
                    rank <- rank - 1 if eligible(tallies, offer) else rank
                    offer <- offer + 1
