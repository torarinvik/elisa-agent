"""
Learners by parts that show each other their parts (THEORY §82).

Every learner shows every part it fitted to every other. A part that is wrong on cases held there goes back with some that
its maker does not hold; the maker adds them and fits again. No case is sent back twice, so this ends
(NCA.challenges_bounded). Then each takes, at every place, the part with most cases behind it.
"""
include "./learner.elisa.inc"

struct ExchangeRule:
    # The most cases sent back with one part, and the most times that all parts are shown, or -1 for no limit.
    most: i64
    rounds: i64
    # Whether each learner counts how many of the parts that each other offers at the end are right.
    recording: bool
    # Whether only one part is shown at each place, that of the learner with most cases there, which the others then take.
    leading: bool

# How many parts were shown and how many cases were sent back.
struct ExchangeCounts:
    parts: i64
    cases: i64

# The learners' addresses, the kept rules each tries, and the numbers by which each calls the others, a row a learner.
struct PartTeam:
    learners: view[uintptr]
    kept: view[uintptr]
    peers: view[i64]

module PartExchange:
    private:
        def member(address: uintptr) -> mutable PartLearner& can[Abort.Panic, Unsafe.PointerCast]:
            assert address != 0
            address.cast[mutable PartLearner&] can Unsafe.PointerCast

        def kept_at(address: uintptr) -> KeptRules& can[Abort.Panic, Unsafe.PointerCast]:
            assert address != 0
            address.cast[KeptRules&] can Unsafe.PointerCast

        # What one learner calls a place of another.
        def place_with(team: PartTeam&, one: usize, other: usize, place: i64) -> i64 error[PartsError] can[PartsCaller, Abort.Panic, Unsafe.PointerCast]:
            return place if one == other
            named: i64 = try PartsAnswers::about(PartsQuestion.Place, member(team.learners[one]).name, 0, member(team.learners[other]).name, place, 0)
            raise PartsError.Malformed if named >= member(team.learners[one]).order.count.i64()
            named

        # Whether no learner had a part from more cases at this place, and none before it one from as many.
        def leads(team: PartTeam&, one: usize, place: i64) -> bool error[PartsError] can[PartsCaller, Abort.Panic, Unsafe.PointerCast]:
            for other in 0..<team.learners.len:
                continue if other == one
                theirs: i64 = member(team.learners[other]).own.cases[try place_with(team, other, one, place)]
                mine: i64 = member(team.learners[one]).own.cases[place]
                return false if theirs > mine or (theirs == mine and other < one)
            true

        # Whether each part of each learner is shown, `width` places a learner.
        def shown(team: PartTeam&, width: usize, leading: bool) -> darray[bool] error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for one in 0..<team.learners.len |all_shown: darray[bool] = []| -> all_shown:
                for place in 0..<width |all_shown|:
                    has_part: bool = place < member(team.learners[one]).own.cases.count and member(team.learners[one]).own.cases[place] >= 0
                    all_shown.push(has_part and (not leading or try leads(team, one, place.i64())))

        def part_of(team: PartTeam&, maker: usize, place: i64, peer: i64) -> OfferedPart can[Abort.Panic, Unsafe.PointerCast]:
            OfferedPart{learner: member(team.learners[maker]).name, rule: PartRules::own(place), cases: member(team.learners[maker]).own.cases[place], asked: member(team.learners[maker]).own.asked[place], peer: peer}

        # The cases a part is wrong on that its maker does not hold, as numbers of the maker's, `most` at most.
        def unknown_cases(team: PartTeam&, maker: usize, receiver: usize, place: i64, most: i64) -> darray[i64] error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            there: i64 = try place_with(team, receiver, maker, place)
            part: OfferedPart = part_of(team, maker, place, -1)
            for case in PartLearning::held(member(team.learners[receiver]), there) |sent: darray[i64] = []| -> sent:
                break if sent.count.i64() >= most
                continue if (try PartsAnswers::about(PartsQuestion.Right, part.learner, part.rule, member(team.learners[receiver]).name, case, 0)) != 0
                _ =
                    known: i64 = try PartsAnswers::about(PartsQuestion.Known, part.learner, 0, member(team.learners[receiver]).name, case, -1)
                    continue if known >= 0 and any one in PartLearning::held(member(team.learners[maker]), place) where one == known
                sent.push(try PartsAnswers::about(PartsQuestion.Hold, part.learner, 0, member(team.learners[receiver]).name, case, 0))

        # Sends back the cases a part is wrong on, and says how many.
        def mended(team: PartTeam&, maker: usize, receiver: usize, place: i64, most: i64) -> i64 error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            region sent_scope:
                sent: darray[i64] = try unknown_cases(team, maker, receiver, place, most)
                if sent.count > 0:
                    try PartLearning::challenge(member(team.learners[maker]), kept_at(team.kept[maker]), place, sent[:])
                return sent.count.i64()

        # Shows a learner's parts to another, sends back what they are wrong on, and counts both.
        def show_parts(team: PartTeam&, maker: usize, receiver: usize, showing: view[bool], most: i64, before: ExchangeCounts) -> ExchangeCounts error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<member(team.learners[maker]).order.count |parts: i64 = before.parts, cases: i64 = before.cases| -> ExchangeCounts{parts: parts, cases: cases}:
                place: i64 = member(team.learners[maker]).order[at]
                continue if not showing[place]
                parts <- parts + 1
                cases <- cases + try mended(team, maker, receiver, place, most)

        def take_part(team: PartTeam&, receiver: usize, place: i64, part: OfferedPart, rule: ExchangeRule&) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if not rule.leading:
                _ = try PartLearning::offer(member(team.learners[receiver]), place, part, rule.most.usize() if rule.most > 0 else 1)
                return
            try PartLearning::find_wrong(member(team.learners[receiver]), place, part, 1)
            if member(team.learners[receiver]).wrong.count == 0:
                try PartLearning::take(member(team.learners[receiver]), place, part)

        # Lets a learner take the parts that another shows at the end.
        def take_parts(team: PartTeam&, maker: usize, receiver: usize, showing: view[bool], rule: ExchangeRule&) -> void error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<member(team.learners[maker]).order.count:
                place: i64 = member(team.learners[maker]).order[at]
                continue if not showing[place]
                try take_part(team, receiver, (try place_with(team, receiver, maker, place)), part_of(team, maker, place, team.peers[receiver * team.learners.len + maker] if rule.recording else -1), rule)

        # Shows every part until none is wrong on what the others hold, and then lets each learner take the best.
        def shown_round(team: PartTeam&, rule: ExchangeRule&, showing: view[bool], width: usize) -> ExchangeCounts error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            told: ExchangeCounts =
                while not quiet and (rule.rounds < 0 or done < rule.rounds) |quiet: bool = false, done: i64 = 0, told: ExchangeCounts = ExchangeCounts{parts: 0, cases: 0}| -> told:
                    before: i64 = told.cases
                    told <- try show_all(team, rule, showing, width, told)
                    done <- done + 1
                    quiet <- told.cases == before
            for receiver in 0..<team.learners.len:
                PartLearning::forget_taken(member(team.learners[receiver]))
                for maker in 0..<team.learners.len:
                    continue if maker == receiver
                    try take_parts(team, maker, receiver, showing[maker * width:(maker + 1) * width], rule)
            told

        def show_all(team: PartTeam&, rule: ExchangeRule&, showing: view[bool], width: usize, before: ExchangeCounts) -> ExchangeCounts error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for pair in 0..<team.learners.len * team.learners.len |told: ExchangeCounts = before| -> told:
                maker, receiver = (pair / team.learners.len, pair % team.learners.len)
                continue if maker == receiver
                told <- try show_parts(team, maker, receiver, showing[maker * width:(maker + 1) * width], rule.most, told)

    public:
        def exchanged(team: PartTeam&, rule: ExchangeRule&) -> ExchangeCounts error[PartsError] can[PartsCaller, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise PartsError.Malformed if team.kept.len != team.learners.len or rule.most < 0 or (rule.recording and team.peers.len != team.learners.len * team.learners.len)
            width: usize =
                for one in 0..<team.learners.len |width: usize = 0| -> width:
                    width <- member(team.learners[one]).order.count if member(team.learners[one]).order.count > width else width
            region showing_scope:
                showing: darray[bool] = try shown(team, width, rule.leading)
                return try shown_round(team, rule, showing[:], width)
