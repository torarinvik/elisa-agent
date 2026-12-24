"""
What is known of experts before they are loaded: how much memory each takes, and which others it may ask, by the numbers that a
program gives them.
"""
struct DescribedExperts:
    numbers: mutable darray[i64]
    sizes: mutable darray[i64]
    needs: mutable darray[darray[i64]]
    # Where the expert with a number stands among them.
    places: mutable dict[i64, usize]

enum ExpertClosure:
    Places(places: darray[i64])
    Unknown(number: i64)

module ExpertDescriptions:
    public:
        def none() -> DescribedExperts can[Memory.Allocate]:
            DescribedExperts{numbers: [], sizes: [], needs: [], places: {}}

        # Takes in an expert whose number is new.
        def add(experts: mutable DescribedExperts&, number: i64, size: i64, needs: view[i64]) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            requires size >= 0
            experts.places <- experts.places.put(number, experts.numbers.count) can Global{Read,Write}
            experts.numbers.push(number)
            experts.sizes.push(size)
            experts.needs.push(needs.clone())

        # The places of these experts and of all that they may ask, each once and before those that it asks, or the number of
        # one that is not described.
        def closed(experts: DescribedExperts&, numbers: view[i64]) -> ExpertClosure can[Memory.Allocate, Abort.Panic]:
            while pending.count > 0 |pending: darray[i64] = [numbers[numbers.len - 1 - back] for back in 0..<numbers.len], seen: darray[bool] = [false for _ in experts.numbers], places: darray[i64] = []| -> ExpertClosure.Places(places):
                place: usize = |pending|
                    number: i64 = pending[pending.count - 1]
                    _ = pending.pop()
                    get experts.places[number] else return ExpertClosure.Unknown(number)
                if not seen[place]:
                    seen[place] <- true
                    places.push(place.i64())
                    pending <- with_last_first(pending, experts.needs[place][:])

    private:
        # Puts these behind the others, the first of them last.
        def with_last_first(pending: mutable darray[i64], more: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<more.len |pending| -> pending:
                pending.push(more[more.len - 1 - back])
