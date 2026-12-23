"""Places in the order in which they were last used. A place is a number from nought on that the owner of the order gives out."""
struct UseNeighbours:
    # Below nought there is none.
    earlier: mutable i64
    later: mutable i64

struct UseOrder:
    neighbours: mutable darray[UseNeighbours]
    oldest: mutable i64
    newest: mutable i64

module UseOrders:
    public:
        def empty() -> UseOrder can[Memory.Allocate]:
            UseOrder{neighbours: [], oldest: -1, newest: -1}

        # Takes in a place that is not in the order, as the one used last. There may be places that are never in it.
        def entered(order: mutable UseOrder&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires place >= 0
            while order.neighbours.count.i64() <= place |order|:
                order.neighbours.push(UseNeighbours{earlier: -1, later: -1})
            order.neighbours[place] <- UseNeighbours{earlier: order.newest, later: -1}
            if order.newest < 0:
                order.oldest <- place
            else:
                order.neighbours[order.newest].later <- place
            order.newest <- place

        def left(order: mutable UseOrder&, place: i64) -> void can[Abort.Panic]:
            earlier: i64 = order.neighbours[place].earlier
            later: i64 = order.neighbours[place].later
            if earlier < 0:
                order.oldest <- later
            else:
                order.neighbours[earlier].later <- later
            if later < 0:
                order.newest <- earlier
            else:
                order.neighbours[later].earlier <- earlier

        # Makes a place in the order the one used last.
        def used(order: mutable UseOrder&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if order.newest == place
            left(order, place)
            entered(order, place)

        # The place used next after one in the order, or below nought.
        def later(order: UseOrder&, place: i64) -> i64 can[Abort.Panic]:
            order.neighbours[place].later

        # All places, the one used longest ago first.
        def listed(order: UseOrder&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while place >= 0 |place: i64 = order.oldest, places: darray[i64] = []| -> places:
                places.push(place)
                place <- later(order, place)
