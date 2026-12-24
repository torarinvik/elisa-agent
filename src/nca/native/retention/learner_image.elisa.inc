# A learner as bytes, to be kept in a file or a store and opened again (THEORY §43).
#
# Eight bytes name the format. Then come the settings and progress, every table as a length and
# its values, all little-endian, and last the SHA-256 digest of what precedes it. What is known
# of the versions' answers is left out: a library may have been replaced since.
include "./learner.elisa.inc"
include "std:sha256.elisa"

@intrinsic("elisa.f64_to_bits")
extern learner_chance_bits(value: f64) -> u64
@intrinsic("elisa.f64_from_bits")
extern learner_chance(bits: u64) -> f64

module LearnerImage:
    private:
        # "ELEARNR" and the format's number.
        const Format: i64 = 0x01524E5241454C45
        const DigestBytes: usize = 32

        def with_number(output: mutable darray[u8], value: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place in 0.u64()..<8 |output| -> output:
                output.push((value.u64() >> (8 * place)).u8())

        def with_numbers(output: mutable darray[u8], values: view[i64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for value in values |written: mutable darray[u8] = with_number(output, values.len.i64())| -> written:
                written <- with_number(written, value)

        def with_bytes(output: mutable darray[u8], values: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: mutable darray[u8] = with_number(output, values.len.i64())
            written.extend(values)
            written

        def with_pool(output: mutable darray[u8], pool: CasePool&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output.with_numbers(pool.numbers[:]).with_numbers(pool.owners[:]).with_bytes(pool.inputs[:]).with_numbers(pool.input_ends[:]).with_bytes(pool.labels[:]).with_numbers(pool.label_ends[:]).with_bytes(pool.baseline[:])

        def with_versions(output: mutable darray[u8], versions: VersionTable&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output.with_bytes(versions.paths[:]).with_numbers(versions.ends[:]).with_numbers(versions.spans[:]).with_bytes(versions.parameters[:]).with_numbers(versions.kinds[:])

        def with_routes(output: mutable darray[u8], routes: RouteTable&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output.with_numbers(routes.places[:]).with_numbers(routes.lost[:]).with_numbers(routes.screened[:]).with_numbers(routes.tallies[:])

        # The format, the settings and the progress.
        def headed(learner: RetainedLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[7] = [Format, learner.settings.answer_bytes, learner.settings.case_bytes, learner_chance_bits(learner.settings.confidence).i64(), learner_chance_bits(learner.settings.screening).i64(), learner.progress.cases, learner.progress.screenings]
            for value in header |output: mutable darray[u8] = []| -> output:
                output <- with_number(output, value)

        def sealed(body: mutable darray[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            _ = |body|
                digest: u8[32] = Sha256::digest(body[:])
                body.extend(digest[:])
            body

        # The value at PLACE, which moves past it.
        def number_at(image: view[u8], place: mutable usize&) -> i64 error[LearnerError] can[Abort.Panic]:
            raise LearnerError.Damaged if image.len < 8 or place > image.len - 8
            value = (word << 8 | image[place + 7 - index].u64() for index in 0.usize()..<8 with word: u64 = 0)
            place <- place + 8
            value.i64()

        # How many values of WIDTH bytes a table holds, its length read at PLACE.
        def length_at(image: view[u8], place: mutable usize&, width: usize) -> usize error[LearnerError] can[Abort.Panic]:
            count = try number_at(image, place)
            raise LearnerError.Damaged if count < 0 or count.usize() > (image.len - place) / width
            count.usize()

        def numbers_at(image: view[u8], place: mutable usize&, values: mutable darray[i64]&) -> void error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<try length_at(image, place, 8) |values, place|:
                values.push(try number_at(image, place))

        def flags_at(image: view[u8], place: mutable usize&, values: mutable darray[u8]&) -> void error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            count = try length_at(image, place, 1)
            values.extend(image[place:place + count])
            place <- place + count

        def pool_at(image: view[u8], place: mutable usize&, pool: mutable CasePool&) -> void error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            try numbers_at(image, place, &pool.numbers)
            try numbers_at(image, place, &pool.owners)
            try flags_at(image, place, &pool.inputs)
            try numbers_at(image, place, &pool.input_ends)
            try flags_at(image, place, &pool.labels)
            try numbers_at(image, place, &pool.label_ends)
            try flags_at(image, place, &pool.baseline)

        # Whether these ends cut so many bytes into pieces, none of them empty.
        def cuts(ends: view[i64], bytes: usize) -> bool can[Abort.Panic]:
            last =
                for end in ends |last: mutable i64 = 0| -> last:
                    return false if end <= last
                    last <- end
            last == bytes.i64()

        def grows(values: view[i64], limit: i64) -> bool can[Abort.Panic]:
            last =
                for value in values |last: mutable i64 = -1| -> last:
                    return false if value <= last
                    last <- value
            last < limit

        def pool_whole(pool: CasePool&, routes: usize, cases: i64) -> bool can[Abort.Panic]:
            return false if not evenly(pool)
            return false if any owner in pool.owners where owner < 0 or owner.usize() >= routes
            return false if any bit in pool.baseline where bit > 1
            grows(pool.numbers[:], cases) and cuts(pool.input_ends[:], pool.inputs.count) and cuts(pool.label_ends[:], pool.labels.count)

        def evenly(pool: CasePool&) -> bool:
            count = pool.numbers.count
            pool.owners.count == count and pool.input_ends.count == count and pool.label_ends.count == count and pool.baseline.count == count

        def versions_whole(versions: VersionTable&) -> bool can[Abort.Panic]:
            count = versions.kinds.count
            return false if versions.ends.count != count or versions.spans.count != 2 * count or not cuts(versions.ends[:], versions.paths.count)
            return false if any end in versions.ends where versions.paths[end - 1] != 0
            return false if any kind in versions.kinds where kind < LearnerParts::FittingLibrary or (kind >= 0 and (kind.usize() >= count or versions.kinds[kind] != LearnerParts::FittingLibrary))
            all version in 0..<count where span_whole(versions, version)

        # Only a fitted version has parameters.
        def span_whole(versions: VersionTable&, version: usize) -> bool can[Abort.Panic]:
            first = versions.spans[2 * version]
            last = versions.spans[2 * version + 1]
            (first == -1 and last == -1) or (versions.kinds[version] >= 0 and first >= 0 and first <= last and last.usize() <= versions.parameters.count)

        def routes_whole(learner: RetainedLearner&) -> bool can[Abort.Panic]:
            count = learner.routes.lost.count
            return false if learner.routes.places.count != 2 * count or learner.routes.screened.count != count or learner.routes.tallies.count != 4 * count
            return false if any route in 0..<count where learner.routes.lost[route] < 0 or not LearnerParts::is_version(&learner.versions, learner.routes.places[2 * route])
            all route in 0..<count where judge_whole(&learner.versions, learner.routes.places[2 * route + 1])

        def judge_whole(versions: VersionTable&, judge: i64) -> bool can[Abort.Panic]:
            judge == -1 or (LearnerParts::is_version(versions, judge) and versions.kinds[judge] == LearnerParts::ExpertLibrary)

        def whole(learner: RetainedLearner&) -> bool can[Abort.Panic]:
            return false if learner.progress.cases < 0 or learner.progress.screenings < 0
            return false if not versions_whole(&learner.versions) or not routes_whole(learner)
            pool_whole(&learner.evidence, learner.routes.lost.count, learner.progress.cases) and pool_whole(&learner.experience, learner.routes.lost.count, learner.progress.cases)

        def undamaged(image: view[u8]) -> bool can[Abort.Panic]:
            return false if image.len < DigestBytes
            digest: u8[32] = Sha256::digest(image[0:image.len - DigestBytes])
            all index in 0..<DigestBytes where digest[index] == image[image.len - DigestBytes + index]

        # Fill an empty learner from what follows its settings, and give where that ends.
        def filled(learner: mutable RetainedLearner&, body: view[u8], start: usize) -> usize error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            place: mutable usize = start
            learner.progress.cases <- try number_at(body, &place)
            learner.progress.screenings <- try number_at(body, &place)
            try pool_at(body, &place, &learner.evidence)
            try pool_at(body, &place, &learner.experience)
            try flags_at(body, &place, &learner.versions.paths)
            try numbers_at(body, &place, &learner.versions.ends)
            try numbers_at(body, &place, &learner.versions.spans)
            try flags_at(body, &place, &learner.versions.parameters)
            try numbers_at(body, &place, &learner.versions.kinds)
            try numbers_at(body, &place, &learner.routes.places)
            try numbers_at(body, &place, &learner.routes.lost)
            try numbers_at(body, &place, &learner.routes.screened)
            try numbers_at(body, &place, &learner.routes.tallies)
            learner.known.resize(learner.evidence.numbers.count)
            learner.outcomes.resize(learner.evidence.numbers.count)
            for index in 0..<learner.known.count |learner|:
                learner.known[index] <- 0
                learner.outcomes[index] <- 0
            place

        # The settings an image starts with, after its format.
        def settings_of(body: view[u8]) -> LearnerSettings error[LearnerError] can[Abort.Panic]:
            place: mutable usize = 0
            raise LearnerError.Damaged if (try number_at(body, &place)) != Format
            answer_bytes = try number_at(body, &place)
            case_bytes = try number_at(body, &place)
            confidence = learner_chance((try number_at(body, &place)).u64())
            LearnerSettings{answer_bytes: answer_bytes, case_bytes: case_bytes, confidence: confidence, screening: learner_chance((try number_at(body, &place)).u64())}

    public:
        const SettingBytes: usize = 40

        # An empty learner.
        def opened(settings: LearnerSettings) -> RetainedLearner error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Setting if not LearnerParts::valid(settings)
            region memory(65536)
            RetainedLearner{
                memory: move memory,
                settings: settings,
                progress: LearnerProgress{cases: 0, screenings: 0},
                evidence: CasePool{numbers: [], owners: [], inputs: [], input_ends: [], labels: [], label_ends: [], baseline: []},
                known: [],
                outcomes: [],
                experience: CasePool{numbers: [], owners: [], inputs: [], input_ends: [], labels: [], label_ends: [], baseline: []},
                versions: VersionTable{paths: [], ends: [], spans: [], parameters: [], kinds: []},
                routes: RouteTable{places: [], lost: [], screened: [], tallies: []}
            }

        def saved(learner: RetainedLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            sealed(headed(learner).with_pool(&learner.evidence).with_pool(&learner.experience).with_versions(&learner.versions).with_routes(&learner.routes))

        # The learner an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> RetainedLearner error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Damaged if not undamaged(image)
            body: view[u8] = image[0:image.len - DigestBytes]
            learner: mutable RetainedLearner = try opened(try settings_of(body))
            raise LearnerError.Damaged if (try filled(&learner, body, SettingBytes)) != body.len or not whole(&learner)
            move learner
