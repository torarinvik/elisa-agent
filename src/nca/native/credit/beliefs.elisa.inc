"""
How much a way is believed at a place (THEORY §82.9, §82.12, §82.14, §82.15).

The belief in a way is its credit at a place, drawn towards its credit at each wider place in turn and then to what it is
believed anywhere, while few cases were seen. With trusts, belief anywhere counts places and not cases: a place has one
vote however many cases it holds. With parts, a way is believed at first by the credit of its parts.
"""
include "./tables.elisa.inc"

extern pow(base: f64, exponent: f64) -> f64

# The votes of the places that lie in no other place met, and the credit that these pass on to the parts of ways.
struct VoteTable:
    # Each way's votes, the ways that have any in the order in which they got them, and how many places voted.
    votes: mutable darray[f64]
    voted: mutable darray[i64]
    places: mutable i64
    # The number of each group of places met, how many of its places voted, and each way's votes there.
    groups: mutable NumberMap
    group_places: mutable darray[i64]
    group_entries: mutable NumberMap
    group_votes: mutable darray[f64]
    # The credit of each part, and of all the parts of each slot.
    parts: mutable darray[f64]
    slots: mutable darray[f64]

# What the learner's own cases and its peers' tables hold, and the votes that follow from both.
struct Beliefs:
    own: mutable CreditTable
    given: mutable CreditTable
    votes: mutable VoteTable
    # Whether belief anywhere counts places, and then for how many of them the first guess counts.
    voting: bool
    trust: mutable f64

module Votes:
    private:
        const Most: i64 = 2147483648

        # What both tables hold for a way at a place.
        def share(beliefs: Beliefs&, place: i64, way: i64) -> f64 can[Abort.Panic]:
            Credits::share(&beliefs.own, place, way) + Credits::share(&beliefs.given, place, way)

        def mark_met(table: CreditTable&, names: CreditNames&, met: mutable view[bool], outer: mutable view[bool]) -> void can[Abort.Panic]:
            for place in table.seen_places |met, outer|:
                continue if place == 0
                met[place] <- true
                for wide in Rows::row(&names.wider, place) |outer|:
                    outer[wide] <- true

        # Counts the places met that lie in no other, by their groups.
        def count_places(beliefs: mutable Beliefs&, names: CreditNames&, inner: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<inner.len.i64() |beliefs|:
                continue if not inner[place]
                beliefs.votes.places <- beliefs.votes.places + 1
                group: i64 = Places::group(names, place)
                known: i64 = NumberMaps::found(&beliefs.votes.groups, group, -1)
                if known >= 0:
                    beliefs.votes.group_places[known] <- beliefs.votes.group_places[known] + 1
                else:
                    NumberMaps::put(&beliefs.votes.groups, group, beliefs.votes.group_places.count.i64())
                    beliefs.votes.group_places.push(1)

        def add_vote(votes: mutable VoteTable&, way: i64, group: i64, vote: f64) -> void can[Memory.Allocate, Abort.Panic]:
            votes.votes[way] <- votes.votes[way] + vote
            _ = |votes|
                key: i64 = group_key(group, way)
                at: i64 = NumberMaps::found(&votes.group_entries, key, -1)
                if at >= 0:
                    votes.group_votes[at] <- votes.group_votes[at] + vote
                else:
                    NumberMaps::put(&votes.group_entries, key, votes.group_votes.count.i64())
                    votes.group_votes.push(vote)

        # Lets a place vote for a way by its credit there.
        def vote(beliefs: mutable Beliefs&, names: CreditNames&, place: i64, way: i64, has_voted: mutable view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            cases: f64 = Credits::count(&beliefs.own, place) + Credits::count(&beliefs.given, place)
            return if not (cases > 0.0)
            beliefs.votes.voted.push(way) if not has_voted[way]
            has_voted[way] <- true
            add_vote(&beliefs.votes, way, NumberMaps::found(&beliefs.votes.groups, Places::group(names, place), 0), share(beliefs, place, way) / cases)

        def vote_all(beliefs: mutable Beliefs&, names: CreditNames&, inner: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            region vote_scope:
                has_voted: mutable darray[bool] = [false for _ in beliefs.votes.votes]
                for at in 0..<beliefs.own.shares.count |beliefs, has_voted|:
                    vote(beliefs, names, beliefs.own.places[at], beliefs.own.ways[at], has_voted[:]) if inner[beliefs.own.places[at]]
                for at in 0..<beliefs.given.shares.count |beliefs, has_voted|:
                    place, way = (beliefs.given.places[at], beliefs.given.ways[at])
                    vote(beliefs, names, place, way, has_voted[:]) if inner[place] and Credits::entry(&beliefs.own, place, way) < 0

        # Passes the credit of a way on to its parts.
        def credit_parts(votes: mutable VoteTable&, names: CreditNames&, way: i64, share: f64) -> void can[Abort.Panic]:
            for part in Rows::row(&names.parts, way) |votes|:
                votes.parts[part] <- votes.parts[part] + share
                votes.slots[names.slots[part]] <- votes.slots[names.slots[part]] + share

        def credit_all_parts(beliefs: mutable Beliefs&, names: CreditNames&) -> void can[Abort.Panic]:
            if beliefs.voting:
                for place in 0..<beliefs.votes.voted.count |beliefs|:
                    way: i64 = beliefs.votes.voted[place]
                    credit_parts(&beliefs.votes, names, way, beliefs.votes.votes[way])
                return
            for at in 0..<beliefs.own.shares.count |beliefs|:
                way: i64 = beliefs.own.ways[at]
                credit_parts(&beliefs.votes, names, way, share(beliefs, 0, way)) if beliefs.own.places[at] == 0
            for at in 0..<beliefs.given.shares.count |beliefs|:
                way: i64 = beliefs.given.ways[at]
                credit_parts(&beliefs.votes, names, way, share(beliefs, 0, way)) if beliefs.given.places[at] == 0 and Credits::entry(&beliefs.own, 0, way) < 0

        def fill_zeros(values: mutable darray[f64]&, count: usize) -> void can[Memory.Allocate]:
            values.resize(0)
            for _ in 0..<count |values|:
                values.push(0.0)

        def cleared(votes: mutable VoteTable&, names: CreditNames&) -> void can[Memory.Allocate, Abort.Panic]:
            fill_zeros(&votes.votes, names.parts.ends.count)
            fill_zeros(&votes.parts, names.slots.count)
            fill_zeros(&votes.slots, names.slots.count)
            votes.voted.resize(0)
            votes.group_places.resize(0)
            votes.group_votes.resize(0)
            votes.places <- 0
            NumberMaps::clear(&votes.groups)
            NumberMaps::clear(&votes.group_entries)

        def group_key(group: i64, way: i64) -> i64:
            requires group >= 0 and way >= 0
            group * Most + way

    public:
        def empty() -> VoteTable can[Memory.Allocate]:
            VoteTable{votes: [], voted: [], places: 0, groups: NumberMaps::empty(), group_places: [], group_entries: NumberMaps::empty(), group_votes: [], parts: [], slots: []}

        # Counts the votes anew after a table changed, where any belief rests on them.
        def tally(beliefs: mutable Beliefs&, names: CreditNames&, parted: bool) -> void can[Memory.Allocate, Abort.Panic]:
            return if not beliefs.voting and not parted
            cleared(&beliefs.votes, names)
            region tally_scope:
                inner: darray[bool] =
                    met: mutable darray[bool] = [false for _ in names.wider.ends]
                    outer: mutable darray[bool] = [false for _ in names.wider.ends]
                    _ = |met, outer|
                        mark_met(&beliefs.own, names, met[:], outer[:])
                        mark_met(&beliefs.given, names, met[:], outer[:])
                    [there and not outer[place] for place, there in met.enumerate()]
                count_places(beliefs, names, inner[:])
                vote_all(beliefs, names, inner[:])
            credit_all_parts(beliefs, names) if parted

        # The votes of a way without those of one group of places, or of none for -1.
        def without(votes: VoteTable&, way: i64, group: i64) -> (votes: f64, places: i64) can[Abort.Panic]:
            all: f64 = votes.votes[way] if way < votes.votes.count.i64() else 0.0
            known: i64 = NumberMaps::found(&votes.groups, group, -1) if group >= 0 else -1
            return (all, votes.places) if known < 0
            at: i64 = NumberMaps::found(&votes.group_entries, group_key(known, way), -1)
            (all - (votes.group_votes[at] if at >= 0 else 0.0), votes.places - votes.group_places[known])

module Believing:
    public:
        # Nothing learned or given. With a trust above 0, belief anywhere counts places.
        def unmet(trust: f64) -> Beliefs can[Memory.Allocate]:
            Beliefs{own: Credits::empty(), given: Credits::empty(), votes: Votes::empty(), voting: trust > 0.0, trust: trust}

        # What a way is believed before any case: its first guess, or with parts the product of the shares of these, each
        # its credit among the parts of its slot drawn towards the first guess of the part.
        def guess(beliefs: Beliefs&, names: CreditNames&, rule: CreditRule&, way: i64) -> f64 can[Abort.Panic]:
            return names.first[way] if not rule.parted
            for part in Rows::row(&names.parts, way) |belief: f64 = 1.0| -> belief:
                belief <-
                    share: f64 = beliefs.votes.parts[part] if part < beliefs.votes.parts.count.i64() else 0.0
                    every: f64 = beliefs.votes.slots[names.slots[part]] if names.slots[part] < beliefs.votes.slots.count.i64() else 0.0
                    belief * ((share + rule.hold * names.first[part]) / (every + rule.hold))

        # The belief in a way where no place speaks. `without` leaves the votes of one group of places out, or -1 none.
        def anywhere(beliefs: Beliefs&, names: CreditNames&, rule: CreditRule&, way: i64, fewer: i64, without: i64, trust: f64) -> f64 can[Abort.Panic]:
            guessed: f64 = guess(beliefs, names, rule, way) * (pow(rule.chance, fewer.f64()) if fewer != 0 else 1.0)
            if beliefs.voting:
                votes, places = Votes::without(&beliefs.votes, way, without)
                (votes + trust * guessed) / (places.f64() + trust)
            else:
                (Credits::share(&beliefs.own, 0, way) + Credits::share(&beliefs.given, 0, way) + rule.weight * guessed) / (Credits::count(&beliefs.own, 0) + Credits::count(&beliefs.given, 0) + rule.weight)

        # Draws a belief towards the credit of the way at a place.
        def drawn(beliefs: Beliefs&, rule: CreditRule&, place: i64, way: i64, belief: f64) -> f64 can[Abort.Panic]:
            (Credits::share(&beliefs.own, place, way) + Credits::share(&beliefs.given, place, way) + rule.weight * belief) / (Credits::count(&beliefs.own, place) + Credits::count(&beliefs.given, place) + rule.weight)

        # The belief in a way at a place, which its case bore out `fewer` times than the most borne out.
        def believed(beliefs: Beliefs&, names: CreditNames&, rule: CreditRule&, place: i64, way: i64, fewer: i64) -> f64 can[Abort.Panic]:
            belief: f64 =
                wider: view[i64] = Rows::row(&names.wider, place)
                for back in 0..<wider.len |belief: f64 = anywhere(beliefs, names, rule, way, fewer, -1, beliefs.trust)| -> belief:
                    belief <- drawn(beliefs, rule, wider[wider.len - 1 - back], way, belief)
            drawn(beliefs, rule, place, way, belief)
