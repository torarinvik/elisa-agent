"""
Bridges from what one expert says to what another expert says, completed by consumers of the latter (THEORY §36.56 to §36.58).

A source and a teacher that take the same inputs are observed together, and a bridge is fitted from what the source says to
what the teacher does. A consumer that takes the teacher's type then completes the route from the inputs, without the teacher.
"""

error BridgeError:
    # A limit is not positive, or there are fewer ways than none.
    Malformed
    # The caller could not go on.
    Stopped

effect BridgeCaller:
    # Fits a bridge between a source and a teacher in one of the ways, and gives its number, or less than 0 to stop.
    def fit(source: i64, teacher: i64, way: i64) -> i64

    # Takes up a route: a bridge and the consumer that completes it. 1, or less than 0 to stop.
    def complete(bridge: i64, consumer: i64) -> i64

# What may be bridged. A type below 0 is none, and leaves its expert out.
struct Bridgeable:
    # Which sources take the inputs, what type each teacher says, and what type each consumer takes.
    sources: view[u8]
    said: view[i64]
    taken: view[i64]

struct BridgeRule:
    # How many ways of fitting there are, and how many routes are wanted at most.
    ways: i64
    most: i64
    # Whether the routes of a pair and a way share one bridge. Otherwise each has its own fitted.
    shared: bool

module Bridging:
    private:
        def fitted(source: i64, teacher: i64, way: i64) -> i64 error[BridgeError] can[BridgeCaller]:
            bridge: i64 = BridgeCaller.fit(source, teacher, way)
            raise BridgeError.Stopped if bridge < 0
            bridge

        # Completes the routes of a pair in one way, no more than `room`, and says how many there were.
        def completed(offered: Bridgeable&, rule: BridgeRule&, source: i64, teacher: i64, way: i64, room: i64) -> i64 error[BridgeError] can[BridgeCaller, Abort.Panic]:
            for consumer, taken in offered.taken.enumerate() |routes: i64 = 0, bridge: i64 = -1| -> routes:
                break if routes >= room
                continue if taken < 0 or taken != offered.said[teacher]
                bridge <- (try fitted(source, teacher, way)) if bridge < 0 or not rule.shared else bridge
                raise BridgeError.Stopped if BridgeCaller.complete(bridge, consumer.i64()) < 0
                routes <- routes + 1

    public:
        # Completes routes in the order of the sources, the teachers, the ways and the consumers, and says how many there were.
        # Nothing is fitted that no consumer takes.
        def routes(offered: Bridgeable&, rule: BridgeRule&) -> i64 error[BridgeError] can[BridgeCaller, Abort.Panic]:
            raise BridgeError.Malformed if rule.most < 1 or rule.ways < 0
            for source, fits in offered.sources.enumerate() |routes: i64 = 0| -> routes:
                continue if fits == 0
                for teacher, said in offered.said.enumerate() |routes|:
                    continue if said < 0
                    for way in 0..<rule.ways |routes|:
                        routes <- routes + (try completed(offered, rule, source.i64(), teacher.i64(), way, rule.most - routes))
