"""
Wholes judged by their parts (THEORY §57).

A whole is good when every part is. Its parts have names, and one learner of the caller serves all the parts of a sort. The
caller numbers the parts of all wholes one after another and asks its learners about them.
"""
include "../planner/rows.elisa.inc"

error WholeError:
    # The parts do not belong to the wholes that are asked about.
    Malformed
    # The caller ended the judging.
    Stopped

# How much speaks for a part and against it.
struct PartVotes:
    good: mutable f64
    bad: mutable f64

effect PartCaller:
    # What the learner of a part says of it. Here and below an answer less than 0 ends the judging.
    def votes(part: i64, votes: mutable PartVotes&) -> i64
    # Tells the learner of a part whether it is good.
    def judge(part: i64, good: bool) -> i64
    # How much a part shows that no good part has shown.
    def unmet(part: i64) -> i64
    # 1 where two parts are the same, else 0.
    def alike(part: i64, other: i64) -> i64

# Wholes one after another: the names of their parts, numbered from 0 and each once in a whole, up to each whole's entry of
# `ends`.
struct NamedParts:
    names: view[i64]
    ends: view[i64]

module Wholes:
    private:
        # Two grounds within this share of one another are taken as equal.
        const Slack: f64 = 0.000000001

        def answered(answer: i64) -> i64 error[WholeError]:
            raise WholeError.Stopped if answer < 0
            answer

        def start(parts: NamedParts&, whole: usize) -> i64 can[Abort.Panic]:
            parts.ends[whole - 1] if whole > 0 else 0

        def voted(part: i64) -> PartVotes error[WholeError] can[PartCaller]:
            votes: mutable PartVotes = PartVotes{good: 0.0, bad: 0.0}
            _ = try answered(PartCaller.votes(part, &votes))
            votes

        # The part that a whole has under each name.
        def named(parts: NamedParts&, whole: usize) -> NumberMap can[Memory.Allocate, Abort.Panic]:
            for part in start(parts, whole)..<parts.ends[whole] |places: NumberMap = NumberMaps::empty()| -> places:
                NumberMaps::put(&places, parts.names[part], part)

        # Whether a part stands in the place of another one of the right whole.
        def differs(parts: NamedParts&, right: NumberMap&, part: i64) -> bool error[WholeError] can[PartCaller, Abort.Panic]:
            other: i64 = NumberMaps::found(right, parts.names[part], -1)
            return false if other < 0
            (try answered(PartCaller.alike(part, other))) == 0

        def differing(parts: NamedParts&, whole: usize, right: usize) -> darray[i64] error[WholeError] can[PartCaller, Memory.Allocate, Abort.Panic]:
            places: NumberMap = named(parts, right)
            [part for part in start(parts, whole)..<parts.ends[whole] if try differs(parts, &places, part)]

        # The greatest ground that is taken as equal to a least one.
        def with_slack(least: f64) -> f64:
            size: f64 = least if least >= 0.0 else -least
            least + Slack * (size if size > 1.0 else 1.0)

        # Of some parts those that their learners have least ground to hold good.
        def least_held(parts: view[i64]) -> darray[i64] error[WholeError] can[PartCaller, Memory.Allocate, Abort.Panic]:
            grounds: darray[f64] =
                for part in parts |grounds: darray[f64] = []| -> grounds:
                    votes: PartVotes = try voted(part)
                    grounds.push(votes.good - votes.bad)
            return [] if grounds.count == 0
            limit: f64 = with_slack(((ground if ground < least else least) for ground in grounds with least: f64 = grounds[0]))
            [part for place, part in parts.enumerate() if grounds[place] <= limit]

        # Of some parts those that show most of what no good part has shown.
        def least_met(parts: view[i64]) -> darray[i64] error[WholeError] can[PartCaller, Memory.Allocate, Abort.Panic]:
            unmet: darray[i64] = [try answered(PartCaller.unmet(part)) for part in parts]
            most: i64 = ((count if count > most else most) for count in unmet with most: i64 = 0)
            [part for place, part in parts.enumerate() if unmet[place] == most]

        # Whether a part of the same name that is the same is among some parts.
        def told(parts: NamedParts&, among: view[i64], part: i64) -> bool error[WholeError] can[PartCaller, Abort.Panic]:
            for other in among:
                continue if parts.names[other] != parts.names[part]
                return true if (try answered(PartCaller.alike(other, part))) != 0
            false

        # Tells a learner whether a part is good unless its votes already say so.
        def record(part: i64, good: bool) -> void error[WholeError] can[PartCaller]:
            _ =
                votes: PartVotes = try voted(part)
                return if (votes.good > votes.bad if good else votes.bad > votes.good)
            _ = try answered(PartCaller.judge(part, good))

        def check(parts: NamedParts&) -> void error[WholeError] can[Abort.Panic]:
            last: i64 =
                for end in parts.ends |last: i64 = 0| -> last:
                    raise WholeError.Malformed if end < last
                    last <- end
            raise WholeError.Malformed if last != parts.names.len.i64()

    public:
        # How many of so many parts are judged bad, and how far the votes against all of them outweigh those for them.
        def against(count: i64) -> (bad: i64, weight: f64) error[WholeError] can[PartCaller]:
            for part in 0..<count |bad: i64 = 0, weight: f64 = 0.0| -> (bad, weight):
                votes: PartVotes = try voted(part)
                bad <- bad + 1 if votes.bad > votes.good else bad
                weight <- weight + votes.bad - votes.good

        # Records a takeover: every part of whole 1, the right one, is good, and of the parts that whole 0 has otherwise those
        # that the learners have least ground to hold good are bad, among equals those that show most of what no good part has
        # shown (§57.3). A part that only one of the two has is not judged.
        def correct(parts: NamedParts&) -> void error[WholeError] can[PartCaller, Memory.Allocate, Abort.Panic]:
            try check(parts)
            raise WholeError.Malformed if parts.ends.len != 2
            for part in parts.ends[0]..<parts.ends[1]:
                _ = try answered(PartCaller.judge(part, true))
            lowest: darray[i64] =
                apart: darray[i64] = try differing(parts, 0, 1)
                try least_held(apart[:])
            for part in try least_met(lowest[:]):
                _ = try answered(PartCaller.judge(part, false))

        # Records what every whole offered tells once the right one is known (§57.5): its parts are good, and a part that
        # another has otherwise is bad. Only what the votes do not already give is recorded.
        def study(parts: NamedParts&, right: i64) -> void error[WholeError] can[PartCaller, Memory.Allocate, Abort.Panic]:
            try check(parts)
            raise WholeError.Malformed if right < 0 or right >= parts.ends.len.i64()
            for part in start(parts, right.usize())..<parts.ends[right]:
                try record(part, true)
            for whole in 0..<parts.ends.len |met: darray[i64] = []|:
                continue if whole.i64() == right
                for part in try differing(parts, whole, right.usize()) |met|:
                    continue if try told(parts, met[:], part)
                    met <- met.push(part)
                    try record(part, false)
