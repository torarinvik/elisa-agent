"""
What the manifest of a learned expert has to say, from the arguments of its object and the manifests of its parts (THEORY §20.3,
§28.5, §36.34). Whoever keeps an expert writes this, and whoever loads one compares with it.
"""
include "./declaring.elisa.inc"
include "./trees.elisa.inc"

const enum LearnedEntry of i8:
    Decoder = 0
    Composition = 1
    Joint = 2
    Correction = 3
    Regional = 4
    Policy = 5
    Tree = 6
    Partition = 7
    Regions = 8
    Projection = 9
    Polynomial = 10
    Prototypes = 11
    Line = 12
    Map = 13
    Application = 14

module LearnedEntries:
    public:
        def name(entry: LearnedEntry) -> sview:
            match entry:
                LearnedEntry.Decoder: "nca/decoder@1"
                LearnedEntry.Composition: "nca/composition@1"
                LearnedEntry.Joint: "nca/joint@1"
                LearnedEntry.Correction: "nca/correction@1"
                LearnedEntry.Regional: "nca/regional@1"
                LearnedEntry.Policy: "nca/regional-policy@1"
                LearnedEntry.Tree: "nca/tree@1"
                LearnedEntry.Partition: "nca/partition@1"
                LearnedEntry.Regions: "nca/regions@1"
                LearnedEntry.Projection: "nca/projection@1"
                LearnedEntry.Polynomial: "nca/polynomial@1"
                LearnedEntry.Prototypes: "nca/prototypes@1"
                LearnedEntry.Line: "nca/affine@1"
                LearnedEntry.Map: "nca/vector-affine@1"
                LearnedEntry.Application: "nca/application@1"

        # Whether an entry makes an expert that stands alone, whose arguments have its contract and its cost.
        def stands_alone(entry: LearnedEntry) -> bool:
            entry is LearnedEntry.Decoder or entry is LearnedEntry.Line or entry is LearnedEntry.Map

        # What an entry makes, or null for one that makes no learned expert.
        def of(name: sview) -> LearnedEntry?:
            entries: LearnedEntry[15] = [
                LearnedEntry.Decoder, LearnedEntry.Composition, LearnedEntry.Joint, LearnedEntry.Correction, LearnedEntry.Regional, LearnedEntry.Policy,
                LearnedEntry.Tree, LearnedEntry.Partition, LearnedEntry.Regions, LearnedEntry.Projection, LearnedEntry.Polynomial, LearnedEntry.Prototypes,
                LearnedEntry.Line, LearnedEntry.Map, LearnedEntry.Application
            ]
            for entry in entries[:] |found: LearnedEntry? = null| -> found:
                if LearnedEntries::name(entry) == name:
                    found <- entry
                    break

# The type of what an encoder gives: its name, its meaning, and those of its arguments by which it is known.
struct EncoderType:
    name: sview
    meaning: sview
    known_by: darray[sview]

module EncoderTypes:
    private:
        def described(entry: LearnedEntry) -> EncoderType error[LearnedObjectError] can[Memory.Allocate]:
            match entry:
                LearnedEntry.Partition: EncoderType{name: "learned-numeric-partition", meaning: "code 0 below boundary; code 1 at or above boundary", known_by: ["boundary"]}
                LearnedEntry.Regions: EncoderType{name: "learned-numeric-regions", meaning: "code is the count of boundaries at or below the observation", known_by: ["boundaries"]}
                LearnedEntry.Projection: EncoderType{name: "learned-vector-projection", meaning: "dot product with direction", known_by: ["direction"]}
                LearnedEntry.Polynomial: EncoderType{name: "polynomial-lift", meaning: "nonconstant monomials by degree then coordinate index", known_by: ["dimension", "degree"]}
                LearnedEntry.Prototypes: EncoderType{name: "learned-prototype-partition", meaning: "nearest Euclidean center; first center breaks ties", known_by: ["centers"]}
                _: raise LearnedObjectError.Malformed

    public:
        # The constructor of what an encoder with these arguments gives that measures `source`.
        def constructor(entry: LearnedEntry, arguments: CanonicalValue&, source: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            form: EncoderType = try described(entry)
            meaning: CanonicalValue =
                whole: CanonicalValue =
                    known_by: darray[CanonicalField] = [CanonicalField{name: name, value: try ProgramSpellings::field(arguments, name)} for name in form.known_by]
                    said: darray[CanonicalField] = [CanonicalField{name: "source", value: source}, CanonicalField{name: "meaning", value: try ProgramSpellings::text(form.meaning)}]
                    try ProgramSpellings::joined(known_by[:], said[:])
                try ProgramSpellings::text(whole.spelling[:].sview())
            fields: darray[CanonicalField] =
                nothing: darray[CanonicalValue] = []
                [
                    CanonicalField{name: "kind", value: try ProgramSpellings::text("constructor")}, CanonicalField{name: "name", value: try ProgramSpellings::text(form.name)},
                    CanonicalField{name: "version", value: try ProgramSpellings::text("1")}, CanonicalField{name: "arity", value: CanonicalValues::whole(0)},
                    CanonicalField{name: "meaning", value: meaning}, CanonicalField{name: "refines", value: CanonicalValues::list(nothing[:])}
                ]
            try ProgramSpellings::object(fields[:])

        # The type that such a constructor builds.
        def built(constructor: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            typed: darray[u8] =
                characters: darray[u8] = PackageObjects::reference(constructor.spelling[:])
                none: darray[sview] = []
                PackageObjects::type_of(characters[:].sview(), none[:])
            try ProgramSpellings::text(typed[:].sview())

module DerivedManifests:
    private:
        def number_in(arguments: CanonicalValue&, name: sview) -> f64 error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            value: CanonicalValue = try ProgramSpellings::field(arguments, name)
            try ProgramSpellings::number(&value)

        def with_contract(contract: CanonicalValue, others: darray[CanonicalField]) -> darray[CanonicalField] can[Memory.Allocate]:
            fields: mutable darray[CanonicalField] = [CanonicalField{name: "contract", value: contract}]
            fields.extend(others[:])
            fields

        def contract_of(manifest: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            try ProgramSpellings::field(manifest, "contract")

        def type_text(manifest: CanonicalValue&) -> darray[u8] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            output: CanonicalValue = try Declarations::output(manifest)
            try ProgramSpellings::characters(&output)

        # `pair[left,right]`, the type of two answers as one value.
        def pair_type(left: CanonicalValue&, right: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            characters: darray[u8] =
                first: darray[u8] = try type_text(left)
                second: darray[u8] = try type_text(right)
                pieces: view[u8][5] = ["pair["[:], first[:], ","[:], second[:], "]"[:]]
                [letter for piece in pieces[:] for letter in piece]
            try ProgramSpellings::text(characters[:].sview())

        def of_head(arguments: CanonicalValue&) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            nothing: darray[CanonicalValue] = []
            [
                CanonicalField{name: "contract", value: try ProgramSpellings::field(arguments, "contract")}, CanonicalField{name: "cost", value: try ProgramSpellings::field(arguments, "cost")},
                CanonicalField{name: "calls", value: CanonicalValues::list(nothing[:])}, CanonicalField{name: "expected_calls", value: CanonicalValues::nothing()},
                CanonicalField{name: "effects", value: CanonicalValues::list(nothing[:])}
            ]

        # Encoding asks nobody, so all but the cost and the type is as the measurement declares it.
        def of_encoder(entry: LearnedEntry, arguments: CanonicalValue&, measurement: CanonicalValue&) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue =
                constructor: CanonicalValue = try EncoderTypes::constructor(entry, arguments, try Declarations::output(measurement))
                try Declarations::giving(measurement, try EncoderTypes::built(&constructor))
            cost: f64 = (try Declarations::cost(measurement)) + (try number_in(arguments, "cost"))
            [
                CanonicalField{name: "contract", value: contract}, CanonicalField{name: "cost", value: try ProgramSpellings::real(cost)},
                CanonicalField{name: "calls", value: try ProgramSpellings::field(measurement, "calls")}, CanonicalField{name: "expected_calls", value: try ProgramSpellings::field(measurement, "expected_calls")},
                CanonicalField{name: "effects", value: try ProgramSpellings::field(measurement, "effects")}
            ]

        def of_delegating(arguments: CanonicalValue&, manifests: view[CanonicalValue]) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            overhead: f64 = try number_in(arguments, "cost")
            with_contract(try contract_of(&manifests[0]), try Declarations::combined(manifests, overhead, false))

        # Whether two values are the same where 1 and 1.0 are.
        def same(left: CanonicalValue, right: CanonicalValue) -> bool can[Abort.Panic, Memory.Allocate]:
            return true if left.spelling[:].sview() == right.spelling[:].sview()
            if CanonicalValues::shape(&left) == CanonicalShape.List and CanonicalValues::shape(&right) == CanonicalShape.List:
                first: darray[CanonicalValue] = CanonicalValues::items(&left)
                second: darray[CanonicalValue] = CanonicalValues::items(&right)
                first.count == second.count and (all place in 0..<first.count where same(first[place], second[place]))
            else:
                number: f64 = get CanonicalValues::number(&left) else return false
                other: f64 = get CanonicalValues::number(&right) else return false
                number == other

        # That all of these take the same, and give the same where `giving` says so.
        def alike(manifests: view[CanonicalValue], giving: bool) -> bool error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for manifest in manifests[1:]:
                contract: CanonicalValue = try contract_of(&manifest)
                other: CanonicalValue = (try contract_of(&manifests[0])) if giving else (try Declarations::giving(&manifests[0], try Declarations::output(&manifest)))
                return false if contract.spelling[:].sview() != other.spelling[:].sview()
            true

        def fitting(entry: LearnedEntry, manifests: view[CanonicalValue]) -> bool error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            match entry:
                LearnedEntry.Composition:
                    contract: CanonicalValue = try contract_of(&manifests[1])
                    wanted: CanonicalValue = try Declarations::for_one(try Declarations::output(&manifests[0]), try Declarations::output(&manifests[1]))
                    contract.spelling[:].sview() == wanted.spelling[:].sview()
                LearnedEntry.Application:
                    raise LearnedObjectError.Malformed if manifests.len < 2
                    contract: CanonicalValue = try contract_of(&manifests[0])
                    wanted: CanonicalValue =
                        given: darray[CanonicalValue] = [try Declarations::output(&feature) for feature in manifests[1:]]
                        try Declarations::for_all(given[:], try Declarations::output(&manifests[0]))
                    contract.spelling[:].sview() == wanted.spelling[:].sview() and (try alike(manifests[1:], false))
                LearnedEntry.Regional: (try alike(manifests, false)) and (try same_experts(manifests))
                LearnedEntry.Policy: (try alike(manifests, false)) and (try same_experts(manifests))
                _: manifests.len < 2 or (try alike(manifests, false))

        # The one in use and the specialists, without the feature between them.
        def same_experts(manifests: view[CanonicalValue]) -> bool error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            experts: darray[CanonicalValue] = [manifest for place, manifest in manifests.enumerate() if place != 1]
            try alike(experts[:], true)

        # A tree takes what its features take, and costs at least what its dearest way does.
        def tree_agrees(manifest: CanonicalValue&, features: view[CanonicalValue], nodes: view[DecisionNode]) -> bool error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for feature in features:
                wanted: CanonicalValue = try Declarations::giving(&feature, try Declarations::output(manifest))
                contract: CanonicalValue = try contract_of(manifest)
                return false if contract.spelling[:].sview() != wanted.spelling[:].sview()
            costs: darray[f64] = [try Declarations::cost(&feature) for feature in features]
            (try Declarations::cost(manifest)) >= DecisionTrees::cost(costs[:], nodes)

    public:
        # What a tree declares beside its cost, from the features that its nodes ask.
        def of_tree(features: view[CanonicalValue], nodes: view[DecisionNode]) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            used: darray[CanonicalValue] =
                asked: darray[bool] =
                    for node in nodes |asked: darray[bool] = [false for _ in features]| -> asked:
                        if node is DecisionNode.Asks(feature, answer, children):
                            raise LearnedObjectError.Malformed if feature >= features.len
                            asked[feature] <- true
                [feature for place, feature in features.enumerate() if asked[place]]
            declared: darray[CanonicalField] = try Declarations::combined(used[:], 0.0, false)
            [field for field in declared if field.name != "cost"]

        # The contract, the cost, the calls and the effects of any expert but a tree, as its manifest has them.
        def derived(entry: LearnedEntry, arguments: CanonicalValue&, manifests: view[CanonicalValue]) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            match entry:
                LearnedEntry.Decoder: try of_head(arguments)
                LearnedEntry.Line: try of_head(arguments)
                LearnedEntry.Map: try of_head(arguments)
                # The head is asked last, though it stands first among the parts.
                LearnedEntry.Application:
                    contract: CanonicalValue = try Declarations::giving(&manifests[1], try Declarations::output(&manifests[0]))
                    asked: darray[CanonicalValue] = [manifests[(place + 1) % manifests.len] for place in 0..<manifests.len]
                    with_contract(contract, try Declarations::combined(asked[:], 0.0, true))
                LearnedEntry.Composition:
                    contract: CanonicalValue = try Declarations::giving(&manifests[0], try Declarations::output(&manifests[1]))
                    with_contract(contract, try Declarations::combined(manifests, 0.0, true))
                LearnedEntry.Joint:
                    contract: CanonicalValue = try Declarations::giving(&manifests[0], try pair_type(&manifests[0], &manifests[1]))
                    overhead: f64 = try number_in(arguments, "pair_cost")
                    with_contract(contract, try Declarations::combined(manifests, overhead, true))
                LearnedEntry.Correction: try of_delegating(arguments, manifests)
                LearnedEntry.Regional: try of_delegating(arguments, manifests)
                LearnedEntry.Policy: try of_delegating(arguments, manifests)
                LearnedEntry.Tree: raise LearnedObjectError.Malformed
                _: try of_encoder(entry, arguments, &manifests[0])

        # Whether the manifest of an object says what follows from its parts, and these fit together.
        def agrees(value: CanonicalValue&, entry: LearnedEntry, arguments: CanonicalValue&, manifests: view[CanonicalValue], expert: Learned) -> bool error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            return false if not (try fitting(entry, manifests))
            manifest: CanonicalValue = try ProgramSpellings::field(value, "manifest")
            return false if not LearnedEntries::stands_alone(entry) and not same(manifest, try ProgramSpellings::field(arguments, "manifest"))
            expected: darray[CanonicalField] =
                if expert is Learned.Tree(features, nodes):
                    raise LearnedObjectError.Malformed if not DecisionTrees::sound(nodes[:], features.count)
                    return false if not (try tree_agrees(&manifest, manifests, nodes[:]))
                    try of_tree(manifests, nodes[:])
                else:
                    try derived(entry, arguments, manifests)
            for field in expected |agreeing: bool = true| -> agreeing:
                agreeing <- agreeing and same(try ProgramSpellings::field(&manifest, field.name), field.value)
