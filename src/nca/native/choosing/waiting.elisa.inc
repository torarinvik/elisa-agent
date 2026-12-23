"""
The experts of one step that wait to be asked, the likeliest for its cost first (THEORY §83.1, §84.2). A branch is what a
router led to, or the first choice: its offers in the order of asking, at no more than the chance of getting there.
Nothing is asked twice in one situation.
"""
include "../memory/ledger.elisa.inc"

struct WaitingOffer:
    # Which expert, by its name's number.
    name: i64
    chance: f64
    cost: f64

struct WaitingBranch:
    chance: f64
    # The number of the situation the branch is about.
    situation: i64
    # Its offers, and the next of them to be asked.
    first: usize
    next: mutable usize
    stop: usize
    # Whether its first offer goes out of turn, for which the allowance has to be asked again.
    proposed: mutable bool

struct WaitingTurn:
    urgency: f64
    turn: i64
    branch: i64

struct WaitingLine:
    offers: mutable darray[WaitingOffer]
    branches: mutable darray[WaitingBranch]
    # A heap, the next to be asked first.
    turns: mutable darray[WaitingTurn]
    # Which names were asked in which situations.
    met: mutable PageLedger
    count: mutable i64

# The offer whose turn it is: its branch, its place in it and its chance. With CHECK the branch proposed it out of turn,
# and it is not taken yet. A branch of -1 says that none waits.
struct OfferTurn:
    branch: i64
    place: i64
    chance: f64
    check: bool

module WaitingLines:
    private:
        const Endless: f64 = 1.7976931348623157e308 * 10.0

        def ahead(left: WaitingTurn, right: WaitingTurn) -> bool:
            left.urgency > right.urgency or (left.urgency == right.urgency and left.turn < right.turn)

        def swapped(turns: mutable darray[WaitingTurn]&, left: usize, right: usize) -> void can[Abort.Panic]:
            kept: WaitingTurn = turns[left]
            turns[left] <- turns[right]
            turns[right] <- kept

        def entered(turns: mutable darray[WaitingTurn]&, turn: WaitingTurn) -> void can[Memory.Allocate, Abort.Panic]:
            turns.push(turn)
            while place > 0 and ahead(turns[place], turns[(place - 1) / 2]) |turns, place: usize = turns.count - 1|:
                swapped(turns, place, (place - 1) / 2)
                place <- (place - 1) / 2

        def left_first(turns: mutable darray[WaitingTurn]&) -> void can[Memory.Allocate, Abort.Panic]:
            requires turns.count > 0
            turns[0] <- turns[turns.count - 1]
            _ = turns.pop()
            while 2 * place + 1 < turns.count |turns, place: usize = 0|:
                child: usize = 2 * place + 2 if 2 * place + 2 < turns.count and ahead(turns[2 * place + 2], turns[2 * place + 1]) else 2 * place + 1
                break if not ahead(turns[child], turns[place])
                swapped(turns, place, child)
                place <- child

        def urgency_of(line: WaitingLine&, branch: i64) -> f64 can[Abort.Panic]:
            offer: WaitingOffer = line.offers[line.branches[branch].next]
            urgency(line.branches[branch].chance * offer.chance, offer.cost)

        # Let a branch wait for its next offer's turn, if it has any left.
        def waited(line: mutable WaitingLine&, branch: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if line.branches[branch].next >= line.branches[branch].stop
            entered(&line.turns, WaitingTurn{urgency: urgency_of(line, branch), turn: line.count, branch: branch})
            line.count <- line.count + 1

        # Note that an expert is asked in a situation. Gives whether that is new.
        def met(line: mutable WaitingLine&, situation: i64, name: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if PageLedgers::held_row(&line.met, situation, name) >= 0
            _ = PageLedgers::hold(&line.met, situation, name, 0)
            true

    public:
        def empty() -> WaitingLine can[Memory.Allocate]:
            WaitingLine{offers: [], branches: [], turns: [], met: PageLedgers::empty(), count: 0}

        # How soon an expert is asked. One that costs nothing goes first.
        def urgency(chance: f64, cost: f64) -> f64:
            chance / cost if cost > 0.0 else Endless

        # The places of experts in the order of asking, equal ones as they came.
        def ranked(chances: view[f64], costs: view[f64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires chances.len == costs.len
            line: mutable WaitingLine = empty()
            for place, chance in chances.enumerate() |line|:
                entered(&line.turns, WaitingTurn{urgency: urgency(chance, costs[place]), turn: place.i64(), branch: 0})
            for _ in chances |line, order: darray[i64] = []| -> order:
                order.push(line.turns[0].turn)
                left_first(&line.turns)

        # For experts in the order of asking, what is lost by asking each first instead, as the usefulness of a row of five
        # terms, and the costs ahead that this saves where it is the one wanted.
        def out_of_turn(chances: view[f64], costs: view[f64], rows: mutable view[f64], saved: mutable view[f64]) -> void can[Abort.Panic]:
            requires costs.len == chances.len and saved.len == chances.len and rows.len == 5 * chances.len
            for place, chance in chances.enumerate() |rows, saved, chance_ahead: f64 = 0.0, cost_ahead: f64 = 0.0|:
                for column in 0..<5 |rows|:
                    rows[5 * place + column] <- 0.0
                rows[5 * place] <-
                    lost: f64 = chance * cost_ahead - costs[place] * chance_ahead
                    lost if lost < 0.0 else 0.0
                saved[place] <- cost_ahead
                chance_ahead += chance
                cost_ahead += costs[place]

        # Nothing waits, and nothing was asked. The arrays keep their room for the next step.
        def cleared(line: mutable WaitingLine&) -> void can[Abort.Panic]:
            line.offers.clear()
            line.branches.clear()
            line.turns.clear()
            PageLedgers::cleared(&line.met)
            line.count <- 0

        # Let offers wait, given in their order of asking. Gives the branch's number.
        def led(line: mutable WaitingLine&, chance: f64, situation: i64, offers: view[WaitingOffer], proposed: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            line.branches.push(WaitingBranch{chance: chance, situation: situation, first: line.offers.count, next: line.offers.count, stop: line.offers.count + offers.len, proposed: proposed})
            for offer in offers |line|:
                line.offers.push(offer)
            waited(line, line.branches.count.i64() - 1)
            line.branches.count.i64() - 1

        # Ask a branch's next offer, unless its expert was asked in this situation already, and let the one after it wait.
        def taken(line: mutable WaitingLine&, branch: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            requires branch >= 0 and branch < line.branches.count.i64() and line.branches[branch].next < line.branches[branch].stop
            line.branches[branch].next <- line.branches[branch].next + 1
            line.branches[branch].proposed <- false
            waited(line, branch)
            met(line, line.branches[branch].situation, line.offers[line.branches[branch].next - 1].name)

        # Whose turn it is. An offer that was proposed out of turn is given before it is taken.
        def following(line: mutable WaitingLine&) -> OfferTurn can[Memory.Allocate, Abort.Panic]:
            while line.turns.count > 0 |line|:
                branch: i64 = line.turns[0].branch
                left_first(&line.turns)
                row: WaitingBranch = line.branches[branch]
                turn: OfferTurn = OfferTurn{branch: branch, place: (row.next - row.first).i64(), chance: row.chance * line.offers[row.next].chance, check: row.proposed}
                return turn if row.proposed or taken(line, branch)
            OfferTurn{branch: -1, place: -1, chance: 0.0, check: false}
