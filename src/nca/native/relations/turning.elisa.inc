"""Which turns of a ring of places carry one set of places onto another (THEORY §55.19)."""
include "../planner/rows.elisa.inc"

module Turning:
    private:
        # The place of a number on a ring.
        def on_ring(number: i64, ring: i64) -> i64:
            requires ring > 0
            (number % ring + ring) % ring

        # The places of some numbers on a ring, each once.
        def places(numbers: view[i64], ring: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for number in numbers |met: NumberMap = NumberMaps::empty(), places: darray[i64] = []| -> places:
                place: i64 = on_ring(number, ring)
                if not NumberMaps::holds(&met, place):
                    NumberMaps::put(&met, place, 1)
                    places.push(place)

        def numbered(numbers: view[i64]) -> NumberMap can[Memory.Allocate, Abort.Panic]:
            for number in numbers |met: NumberMap = NumberMaps::empty()| -> met:
                NumberMaps::put(&met, number, 1)

    public:
        # The turns that carry the first set onto the second, the smallest first. No turn does where the second has a number that
        # is no place of the ring, or where there is no ring.
        def turns(ring: i64, first: view[i64], second: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if ring < 1 or any place in second where place < 0 or place >= ring
            wanted: NumberMap = numbered(second)
            held: darray[i64] = places(first, ring)
            return [] if held.count != wanted.used
            for by in 0..<ring |turns: darray[i64] = []| -> turns:
                turns.push(by) if all place in held[:] where NumberMaps::holds(&wanted, on_ring(place + by, ring))
