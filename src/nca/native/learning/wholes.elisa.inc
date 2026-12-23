"""
Wholes judged by their parts (THEORY §57). A whole is good when every part is, and one learner serves all the parts of a
sort, so that what is taught of one part holds of the others. How a situation splits into parts, and which learner
serves a part, only the caller knows: the rule asks for the votes on a part and says which parts to judge.
"""

error PartError:
    # The wholes are laid out in no way that the rule can read.
    Malformed
    # A learner refused, or its caller did.
    Refused

# The weights that hold a part good and bad.
struct PartVotes:
    good: f64
    bad: f64

# What the rule asks of the caller. A part is named by its place among the parts of the wholes given.
effect PartLearners:
    def votes(part: usize) -> PartVotes error[PartError]
    # How much a part shows that no part judged good has shown.
    def unmet(part: usize) -> i64 error[PartError]
    def judge(part: usize, good: bool) -> void error[PartError]
    # Whether two parts of the same name are the same.
    def same(part: usize, other: usize) -> bool error[PartError]

# Wholes laid end to end: a number for the name of each part, once in a whole, and where the parts of each whole end.
struct LaidWholes:
    names: view[i64]
    ends: view[i64]

# How many parts are judged bad, and how far the votes against all parts outweigh those for them.
struct AgainstWhole:
    parts: i64
    weight: f64

module Wholes:
    public:
        # Whether the ends never fall and the last is the number of parts.
        def well_laid(wholes: LaidWholes&) -> bool can[Abort.Panic]:
            return wholes.names.len == 0 if wholes.ends.len == 0
            rising: bool = all whole in 0..<wholes.ends.len where wholes.ends[whole] >= (0 if whole == 0 else wholes.ends[whole - 1])
            rising and wholes.ends[wholes.ends.len - 1].usize() == wholes.names.len

        # What speaks against each whole.
        def against(wholes: LaidWholes&) -> darray[AgainstWhole] error[PartError] can[PartLearners, Memory.Allocate, Abort.Panic]:
            raise PartError.Malformed if not well_laid(wholes)
            for whole in 0..<wholes.ends.len |found: darray[AgainstWhole] = []| -> found:
                found.push(try weighed(first(wholes, whole), stop(wholes, whole)))

        # What speaks against the whole whose parts lie from a place to before another.
        def weighed(start: usize, end: usize) -> AgainstWhole error[PartError] can[PartLearners, Abort.Panic]:
            for part in start..<end |parts: i64 = 0, weight: f64 = 0.0| -> AgainstWhole{parts: parts, weight: weight}:
                votes: PartVotes = try PartLearners.votes(part)
                parts <- parts + (1 if votes.bad > votes.good else 0)
                weight <- weight + votes.bad - votes.good

        # The places of the least of several rows of as many numbers each, an earlier number counting before a later one.
        def level(scores: view[f64], rows: usize) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            requires rows > 0 and scores.len % rows == 0
            width: usize = scores.len / rows
            least: usize = (place if order(scores, width, place, best) < 0 else best for place in 0..<rows with best: usize = 0)
            [place for place in 0..<rows if order(scores, width, place, least) == 0]

        # A takeover: `right`, the second of two wholes, was taken in place of the first. Every part of it is good, and some
        # part that the first has otherwise is bad. Of those the ones the votes hold least good are judged bad, and
        # among these the ones that show most of what no good part has shown (§57.3); all of them where nothing tells
        # them apart. A part that only one of the two has is not judged.
        def correct(wholes: LaidWholes&) -> void error[PartError] can[PartLearners, Memory.Allocate, Abort.Panic]:
            raise PartError.Malformed if wholes.ends.len != 2 or not well_laid(wholes)
            for part in first(wholes, 1)..<stop(wholes, 1):
                try PartLearners.judge(part, true)
            lowest: darray[usize] = try least_held(wholes)
            unmet: darray[i64] = [try PartLearners.unmet(part) for part in lowest]
            most: i64 = (max(high, count) for count in unmet with high: i64 = 0)
            for place, part in lowest.enumerate():
                continue if unmet[place] != most
                try PartLearners.judge(part, false)

        # What the wholes offered tell once it is known which is right (§57.5): each of its parts is good, and a part that
        # another whole has otherwise is bad, the rest being as shown. Only what the votes do not give already is judged.
        def study(wholes: LaidWholes&, right: usize) -> void error[PartError] can[PartLearners, Memory.Allocate, Abort.Panic]:
            raise PartError.Malformed if right >= wholes.ends.len or not well_laid(wholes)
            for part in first(wholes, right)..<stop(wholes, right):
                try teach(part, true)
            for whole in 0..<wholes.ends.len |told: darray[usize] = []|:
                continue if whole == right
                for part in first(wholes, whole)..<stop(wholes, whole) |told|:
                    continue if not (try told_anew(wholes, part, right, told[:]))
                    told <- told.push(part)
                    try teach(part, false)

    private:
        # Two grounds within this share of one another are taken as equal.
        const Slack: f64 = 1e-9

        def first(wholes: LaidWholes&, whole: usize) -> usize can[Abort.Panic]:
            0 if whole == 0 else wholes.ends[whole - 1].usize()

        def stop(wholes: LaidWholes&, whole: usize) -> usize can[Abort.Panic]:
            wholes.ends[whole].usize()

        # Below 0 where one row comes before another, and 0 where they are equal.
        def order(scores: view[f64], width: usize, row: usize, other: usize) -> i64 can[Abort.Panic]:
            for place in 0..<width:
                one: f64 = scores[row * width + place]
                two: f64 = scores[other * width + place]
                return -1 if one < two
                return 1 if one > two
            0

        # Judge a part, unless the votes say so already.
        def teach(part: usize, good: bool) -> void error[PartError] can[PartLearners, Abort.Panic]:
            _ =
                votes: PartVotes = try PartLearners.votes(part)
                return if (votes.good > votes.bad if good else votes.bad > votes.good)
            try PartLearners.judge(part, good)

        # Whether a whole has a part of the same name that is not the same.
        def otherwise(wholes: LaidWholes&, part: usize, whole: usize) -> bool error[PartError] can[PartLearners, Abort.Panic]:
            other: usize = get counterpart(wholes, part, whole) else return false
            not (try PartLearners.same(other, part))

        # The part of a whole that has the same name, or null.
        def counterpart(wholes: LaidWholes&, part: usize, whole: usize) -> usize? can[Abort.Panic]:
            for other in first(wholes, whole)..<stop(wholes, whole):
                return other if wholes.names[other] == wholes.names[part]
            null

        # The parts that the first whole has otherwise than the second and that the votes hold least good.
        def least_held(wholes: LaidWholes&) -> darray[usize] error[PartError] can[PartLearners, Memory.Allocate, Abort.Panic]:
            for part in 0..<stop(wholes, 0) |differing: darray[usize] = [], grounds: darray[f64] = []| -> [part for place, part in differing.enumerate() if grounds[place] <= bound(grounds[:])]:
                continue if not (try otherwise(wholes, part, 1))
                votes: PartVotes = try PartLearners.votes(part)
                differing.push(part)
                grounds.push(votes.good - votes.bad)

        # The largest ground that counts as the least.
        def bound(grounds: view[f64]) -> f64 can[Abort.Panic]:
            requires grounds.len > 0
            least: f64 = (min(low, ground) for ground in grounds with low: f64 = grounds[0])
            least + Slack * max(1.0, max(least, -least))

        # Whether the right whole has the part otherwise and none of the parts told is the same.
        def told_anew(wholes: LaidWholes&, part: usize, right: usize, told: view[usize]) -> bool error[PartError] can[PartLearners, Abort.Panic]:
            return false if not (try otherwise(wholes, part, right))
            for earlier in told:
                continue if wholes.names[earlier] != wholes.names[part]
                return false if try PartLearners.same(earlier, part)
            true
