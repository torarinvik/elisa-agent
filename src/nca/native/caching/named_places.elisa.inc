"""
Places for names, which are any bytes. A place is a number from nought on, and is given out again after its name left. Whoever
keeps something by such places keeps rows beside them.
"""
include "std:collections.elisa"
include "std:elisacore_runtime_string_hash.elisa"

struct NamedPlaces:
    names: mutable darray[darray[u8]]
    # The next place whose name has the same hash, below nought for none.
    collisions: mutable darray[i64]
    heads: mutable dict[u64, i64]
    vacant: mutable darray[i64]

module Places:
    private:
        def written(target: mutable darray[u8]&, name: view[u8]) -> void can[Memory.Allocate]:
            target.clear()
            target.extend(name)

        # A place that is free.
        def opened(places: mutable NamedPlaces&) -> i64 can[Memory.Allocate, Abort.Panic]:
            if places.vacant.count > 0:
                place: i64 = places.vacant[places.vacant.count - 1]
                _ = places.vacant.pop()
                return place
            places.names.push([])
            places.collisions.push(-1)
            places.names.count.i64() - 1

        # The place whose name stands before that of another with the same hash.
        def before(places: NamedPlaces&, first: i64, place: i64) -> i64 can[Abort.Panic]:
            while places.collisions[before] != place |before: i64 = first| -> before:
                before <- places.collisions[before]

    public:
        def none() -> NamedPlaces can[Memory.Allocate]:
            NamedPlaces{names: [], collisions: [], heads: {}, vacant: []}

        # How many places there have ever been at once.
        def room(places: NamedPlaces&) -> i64:
            places.names.count.i64()

        def count(places: NamedPlaces&) -> i64:
            (places.names.count - places.vacant.count).i64()

        def name[@storage](places: NamedPlaces& @storage, place: i64) -> view[u8] @storage can[Abort.Panic]:
            places.names[place][:]

        # The place of a name, or below nought if it has none.
        def of(places: NamedPlaces&, name: view[u8]) -> i64 can[Abort.Panic]:
            while place >= 0 |place: i64 = get places.heads[hash_sview(name.sview())] else -1| -> place:
                break if places.names[place][:].sview() == name.sview()
                place <- places.collisions[place]

        # A place for a name that has none. It is the number of places so far if every one of them is taken.
        def entered(places: mutable NamedPlaces&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = opened(places)
            written(&places.names[place], name)
            _ = |places|
                hash: u64 = hash_sview(name.sview())
                places.collisions[place] <- get places.heads[hash] else -1
                places.heads <- places.heads.put(hash, place) can Global{Read,Write}
            place

        def left(places: mutable NamedPlaces&, place: i64) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            _ = |places|
                hash: u64 = hash_sview(places.names[place][:].sview())
                next: i64 = places.collisions[place]
                first: i64 = get places.heads[hash] else -1
                if first != place:
                    places.collisions[before(places, first, place)] <- next
                elif next < 0:
                    places.heads <- places.heads.remove(hash) can Global{Read,Write}
                else:
                    places.heads <- places.heads.put(hash, next) can Global{Read,Write}
            places.vacant.push(place)
