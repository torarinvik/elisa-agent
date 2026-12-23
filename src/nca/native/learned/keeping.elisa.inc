"""
Keeps learned experts as objects of a store (THEORY §36.11, §36.16, §36.34).
"""
include "./deriving.elisa.inc"

# An object that others name.
struct NamedObject:
    object: usize
    reference: CanonicalValue
    manifest: CanonicalValue

struct KeptExperts:
    # The object of each expert that was kept, by its number.
    objects: mutable NumberMap

module LearnedKeeping:
    private:
        def put(store: mutable PackageStore&, value: CanonicalValue) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            catch PackageStores::put_encoding(store, value.spelling[:]):
                number: number
                error reason: raise LearnedObjectError.Store(reason)

        def references(parts: view[NamedObject]) -> CanonicalValue can[Abort.Panic, Memory.Allocate]:
            items: darray[CanonicalValue] = [part.reference for part in parts]
            CanonicalValues::list(items[:])

        # Every part is the only expert that its object is.
        def indices(parts: view[NamedObject]) -> CanonicalValue can[Abort.Panic, Memory.Allocate]:
            items: darray[CanonicalValue] = [CanonicalValues::whole(0) for _ in parts]
            CanonicalValues::list(items[:])

        def manifests(parts: view[NamedObject]) -> darray[CanonicalValue] can[Memory.Allocate]:
            [part.manifest for part in parts]

        # Puts an expert into the store.
        def put_expert(store: mutable PackageStore&, manifest: CanonicalValue, entry: sview, arguments: CanonicalValue, size: i64, parts: view[NamedObject]) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            fields: mutable darray[CanonicalField] = [
                CanonicalField{name: "kind", value: try Spellings::text("primitive")}, CanonicalField{name: "manifest", value: manifest},
                CanonicalField{name: "entry", value: try Spellings::text(entry)}, CanonicalField{name: "arguments", value: arguments},
                CanonicalField{name: "weights", value: CanonicalValues::nothing()}, CanonicalField{name: "size", value: CanonicalValues::whole(size)}
            ]
            fields <- fields.push(CanonicalField{name: "dependencies", value: references(parts)}) if parts.len > 0 else fields
            try put(store, try Spellings::object(fields[:]))

        def with_manifest(arguments: CanonicalValue, manifest: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            added: darray[CanonicalField] = [CanonicalField{name: "manifest", value: manifest}]
            try Spellings::changed(&arguments, added[:])

        def named(manifest: CanonicalValue&, identity: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            changes: darray[CanonicalField] = [CanonicalField{name: "module_id", value: identity}]
            try Spellings::changed(manifest, changes[:])

        # Two fields as an object, of which the second has the references.
        def identified(name: sview, value: CanonicalValue, parts: view[NamedObject]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            both: darray[CanonicalField] = [CanonicalField{name: name, value: value}, CanonicalField{name: "dependencies", value: references(parts)}]
            try Spellings::object(both[:])

        def spelled(key: ValueKey) -> CanonicalValue error[LearnedObjectError] can[LearnedKeeper]:
            get LearnedKeeper.spelled(key) else raise LearnedObjectError.Value

        # Pairs of a key and its label in the order in which the keys are spelled.
        def table(labels: view[Keyed[ValueKey]]) -> CanonicalValue error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            for label in labels |keys: darray[darray[u8]] = [], pairs: darray[CanonicalValue] = []| -> CanonicalValues::list(pairs[:]):
                key: CanonicalValue = try spelled(label.key)
                place: usize = (count + (1 if Declarations::comes_before(known[:], key.spelling[:]) else 0) for known in keys with count: usize = 0)
                pairs <- inserted(pairs, place, Spellings::pair(key, try spelled(label.target)))
                keys <- inserted(keys, place, key.spelling)

        def inserted[T](items: darray[T], place: usize, item: T) -> darray[T] can[Abort.Panic, Memory.Allocate]:
            for at in 0..<items.count + 1 |longer: darray[T] = []| -> longer:
                longer <- longer.push(items[at] if at < place else (item if at == place else items[at - 1]))

        # The object of an expert, with what others say of it.
        def object_named(store: PackageStore&, expert: ExpertNumber, object: usize) -> NamedObject error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            raise LearnedObjectError.Part(expert) if object >= PackageStores::count(store)
            value: CanonicalValue = CanonicalValue{spelling: PackageStores::encoding(store, object).clone()}
            manifest: CanonicalValue = get CanonicalValues::field(&value, "manifest") else raise LearnedObjectError.Part(expert)
            NamedObject{object: object, reference: try Spellings::reference(&value), manifest: manifest}

        # A manifest of an expert that has no part whose version it could take over.
        def new_manifest(name: sview, fields: darray[CanonicalField]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            named_fields: mutable darray[CanonicalField] = [CanonicalField{name: "module_id", value: try Spellings::text(name)}, CanonicalField{name: "version", value: try Spellings::text("1")}]
            named_fields.extend(fields[:])
            try Spellings::object(named_fields[:])

        # The manifest of an expert that stands in for the first of its parts or goes on from it.
        def taken_over(entry: LearnedEntry, arguments: CanonicalValue&, parts: view[NamedObject]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            changes: darray[CanonicalField] =
                declared: darray[CanonicalValue] = manifests(parts)
                try DerivedManifests::derived(entry, arguments, declared[:])
            try Spellings::changed(&parts[0].manifest, changes[:])

        # Puts an expert under the name that follows from `identity`.
        def put_named(store: mutable PackageStore&, entry: LearnedEntry, name: sview, identity: CanonicalValue, manifest: CanonicalValue, arguments: CanonicalValue, size: i64, parts: view[NamedObject]) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            known: CanonicalValue = try named(&manifest, try Spellings::identity(name, &identity))
            try put_expert(store, known, LearnedEntries::name(entry), try with_manifest(arguments, known), size, parts)

        # A table that stands alone. Its input is of the type that `contract` says.
        def decoder(store: mutable PackageStore&, contract: CanonicalValue, declaration: LearnedDeclaration, labels: view[Keyed[ValueKey]], otherwise: ValueKey) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue =
                fields: darray[CanonicalField] = [
                    CanonicalField{name: "contract", value: contract}, CanonicalField{name: "table", value: try table(labels)},
                    CanonicalField{name: "fallback", value: try spelled(otherwise)}, CanonicalField{name: "cost", value: declaration.overhead}
                ]
                try Spellings::object(fields[:])
            identity: CanonicalValue = try Spellings::identity("learned-decoder", &arguments)
            manifest: CanonicalValue =
                none: darray[CanonicalValue] = []
                try new_manifest("learned-decoder", try DerivedManifests::derived(LearnedEntry.Decoder, &arguments, none[:]))
            parts: darray[NamedObject] = []
            try put_expert(store, try named(&manifest, identity), LearnedEntries::name(LearnedEntry.Decoder), try named(&arguments, identity), declaration.size, parts[:])

        # A head on what a feature says.
        def composition(store: mutable PackageStore&, parts: view[NamedObject], size: i64) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue =
                own: darray[CanonicalField] = [CanonicalField{name: "indices", value: indices(parts)}]
                try Spellings::object(own[:])
            manifest: CanonicalValue = try taken_over(LearnedEntry.Composition, &arguments, parts)
            identity: CanonicalValue =
                made: darray[CanonicalField] = [CanonicalField{name: "contract", value: try Spellings::field(&manifest, "contract")}, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "dependencies", value: references(parts)}]
                try Spellings::object(made[:])
            try put_named(store, LearnedEntry.Composition, "learned-composition", identity, manifest, arguments, size, parts)

        def joint(store: mutable PackageStore&, parts: view[NamedObject], declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue =
                own: darray[CanonicalField] = [CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "pair_cost", value: declaration.overhead}]
                try Spellings::object(own[:])
            manifest: CanonicalValue =
                declared: darray[CanonicalValue] = manifests(parts)
                try new_manifest("learned-joint", try DerivedManifests::derived(LearnedEntry.Joint, &arguments, declared[:]))
            identity: CanonicalValue =
                added: darray[CanonicalField] = [CanonicalField{name: "dependencies", value: references(parts)}]
                try Spellings::changed(&arguments, added[:])
            try put_named(store, LearnedEntry.Joint, "learned-joint", identity, manifest, arguments, declaration.size, parts)

        # An expert that asks the first of its parts or something else. `own` is what it is given besides its parts and its cost.
        def delegating(store: mutable PackageStore&, parts: view[NamedObject], declaration: LearnedDeclaration, name: sview, entry: LearnedEntry, own: CanonicalField) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue =
                fields: darray[CanonicalField] = [own, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "cost", value: declaration.overhead}]
                try Spellings::object(fields[:])
            manifest: CanonicalValue = try taken_over(entry, &arguments, parts)
            try put_named(store, entry, name, try identified("parameters", arguments, parts), manifest, arguments, declaration.size, parts)

        # The entry of an expert that measures and then encodes, and the arguments that say how.
        struct EncoderForm:
            entry: LearnedEntry
            parameters: darray[CanonicalField]

        def rows(numbers: view[f64], width: usize) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            items: darray[CanonicalValue] = [try Spellings::reals(numbers[row * width:(row + 1) * width]) for row in 0..<numbers.len / width]
            CanonicalValues::list(items[:])

        def product_count(dimension: usize, degree: usize, most: usize) -> i64 error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            catch MonomialBases::upto(dimension, degree, most):
                basis: basis.offsets.count.i64() - 1
                error _: raise LearnedObjectError.Malformed

        def encoder_form(expert: ExpertNumber, work: LearnedWork) -> EncoderForm error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            match work:
                LearnedWork.Table(labels, otherwise): raise LearnedObjectError.Formless(expert)
                LearnedWork.Cuts(cuts):
                    fields: darray[CanonicalField] = [CanonicalField{name: "boundaries", value: try Spellings::reals(cuts[:])}]
                    EncoderForm{entry: LearnedEntry.Regions, parameters: fields}
                LearnedWork.Projection(direction):
                    fields: darray[CanonicalField] = [CanonicalField{name: "direction", value: try Spellings::reals(direction[:])}]
                    EncoderForm{entry: LearnedEntry.Projection, parameters: fields}
                LearnedWork.Nearest(dimension, centers):
                    fields: darray[CanonicalField] = [CanonicalField{name: "centers", value: try rows(centers[:], dimension)}]
                    EncoderForm{entry: LearnedEntry.Prototypes, parameters: fields}
                LearnedWork.Products(dimension, degree, most):
                    fields: darray[CanonicalField] = [
                        CanonicalField{name: "dimension", value: CanonicalValues::whole(dimension.i64())}, CanonicalField{name: "degree", value: CanonicalValues::whole(degree.i64())},
                        CanonicalField{name: "max_terms", value: CanonicalValues::whole(max(1, try product_count(dimension, degree, most)))}
                    ]
                    EncoderForm{entry: LearnedEntry.Polynomial, parameters: fields}

        # An encoder on a measurement, after the type of what it gives.
        def encoder(store: mutable PackageStore&, measurement: view[NamedObject], form: EncoderForm, declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue =
                cost: CanonicalValue = try Spellings::real(try Spellings::number(&declaration.overhead))
                own: darray[CanonicalField] = [CanonicalField{name: "index", value: CanonicalValues::whole(0)}, CanonicalField{name: "cost", value: cost}]
                try Spellings::joined(form.parameters[:], own[:])
            identity: CanonicalValue = |store|
                constructor: CanonicalValue = try EncoderTypes::constructor(form.entry, &arguments, try Declarations::output(&measurement[0].manifest))
                made: darray[CanonicalField] = [CanonicalField{name: "parameters", value: arguments}, CanonicalField{name: "measurement", value: measurement[0].reference}, CanonicalField{name: "constructor", value: try Spellings::reference(&constructor)}]
                _ = |store|
                    try put(store, constructor)
                try Spellings::object(made[:])
            manifest: CanonicalValue = try taken_over(form.entry, &arguments, measurement)
            try put_named(store, form.entry, "learned-numeric", identity, manifest, arguments, declaration.size, measurement)

        def node_value(expert: ExpertNumber, node: DecisionNode) -> CanonicalValue error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            children: darray[CanonicalValue] =
                match node:
                    DecisionNode.Asks(feature, answer, children): [Spellings::pair(try spelled(child.key), CanonicalValues::whole(child.target.i64())) for child in children]
                    DecisionNode.Gives(answer): []
            nothing: darray[CanonicalValue] = []
            fields: darray[CanonicalField] = [
                CanonicalField{name: "chosen", value: try chosen(expert, node)}, CanonicalField{name: "feature", value: asked_feature(node)},
                CanonicalField{name: "counts", value: CanonicalValues::list(nothing[:])}, CanonicalField{name: "children", value: CanonicalValues::list(children[:])}
            ]
            try Spellings::object(fields[:])

        def asked_feature(node: DecisionNode) -> CanonicalValue can[Abort.Panic, Memory.Allocate]:
            match node:
                DecisionNode.Asks(feature, answer, children): CanonicalValues::whole(feature.i64())
                DecisionNode.Gives(answer): CanonicalValues::nothing()

        def chosen(expert: ExpertNumber, node: DecisionNode) -> CanonicalValue error[LearnedObjectError] can[LearnedKeeper]:
            answer: NodeAnswer =
                match node:
                    DecisionNode.Asks(feature, answer, children): answer
                    DecisionNode.Gives(answer): answer
            match answer:
                NodeAnswer.Label(label): try spelled(label)
                NodeAnswer.Code(code): raise LearnedObjectError.Formless(expert)

        def tree(store: mutable PackageStore&, expert: ExpertNumber, features: view[NamedObject], nodes: view[DecisionNode], declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            manifest: CanonicalValue =
                declared: darray[CanonicalValue] = manifests(features)
                cost: CanonicalValue =
                    costs: darray[f64] = [try Declarations::cost(&feature) for feature in declared]
                    try Spellings::real((try Spellings::number(&declaration.overhead)) + LearnedExperts::tree_cost(costs[:], nodes))
                fields: mutable darray[CanonicalField] = [CanonicalField{name: "contract", value: declaration.contract}, CanonicalField{name: "cost", value: cost}]
                fields.extend((try DerivedManifests::of_tree(declared[:], nodes))[:])
                try new_manifest("learned-feature-tree", fields)
            arguments: CanonicalValue =
                values: darray[CanonicalValue] = [try node_value(expert, node) for node in nodes]
                own: darray[CanonicalField] = [CanonicalField{name: "manifest", value: manifest}, CanonicalField{name: "nodes", value: CanonicalValues::list(values[:])}, CanonicalField{name: "indices", value: indices(features)}]
                try Spellings::object(own[:])
            try put_named(store, LearnedEntry.Tree, "learned-tree", try identified("model", arguments, features), manifest, arguments, declaration.size, features)

        def measured(store: mutable PackageStore&, expert: ExpertNumber, measurement: NamedObject, work: LearnedWork, declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            if work is LearnedWork.Table(labels, otherwise):
                both: darray[NamedObject] = |store|
                    head: usize = |store|
                        contract: CanonicalValue = try Declarations::for_one(try Declarations::output(&measurement.manifest), try Spellings::field(&declaration.contract, "output"))
                        try decoder(store, contract, declaration, labels[:], otherwise)
                    [measurement, try object_named(store, expert, head)]
                try composition(store, both[:], declaration.size)
            else:
                only: darray[NamedObject] = [measurement]
                try encoder(store, only[:], try encoder_form(expert, work), declaration)

        def kept_parts(kept: mutable KeptExperts&, learned: LearnedParts&, store: mutable PackageStore&, experts: view[ExpertNumber]) -> darray[NamedObject] error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            for expert in experts |parts: darray[NamedObject] = [], kept, store| -> parts:
                object: usize = try keep(kept, learned, store, expert)
                parts.push(try object_named(store, expert, object))

        def keep_made(kept: mutable KeptExperts&, learned: LearnedParts&, store: mutable PackageStore&, expert: ExpertNumber, made: Learned) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            parts: darray[NamedObject] = try kept_parts(kept, learned, store, LearnedExperts::parts(made)[:])
            declaration: LearnedDeclaration = LearnedKeeper.declared(expert)
            match made:
                Learned.Decoded(feature, head): try composition(store, parts[:], declaration.size)
                Learned.Measured(measurement, work): try measured(store, expert, parts[0], work, declaration)
                Learned.Applied(work):
                    if work is LearnedWork.Table(labels, otherwise):
                        try decoder(store, declaration.contract, declaration, labels[:], otherwise)
                    else:
                        raise LearnedObjectError.Formless(expert)
                Learned.Joint(left, right): try joint(store, parts[:], declaration)
                Learned.Corrected(incumbent, feature, labels):
                    try delegating(store, parts[:], declaration, "learned-correction", LearnedEntry.Correction, CanonicalField{name: "table", value: try table(labels[:])})
                Learned.Regional(incumbent, feature, regions):
                    keys: darray[CanonicalValue] = [try spelled(region.key) for region in regions]
                    try delegating(store, parts[:], declaration, "learned-regional", LearnedEntry.Policy, CanonicalField{name: "keys", value: CanonicalValues::list(keys[:])})
                Learned.Tree(features, nodes): try tree(store, expert, parts[:], nodes[:], declaration)

    public:
        def nothing_kept() -> KeptExperts can[Memory.Allocate]:
            KeptExperts{objects: NumberMaps::empty()}

        # Puts an expert into the store with all that it is made of, each once, and gives the number of its object. What `kept`
        # knows is not put again. An error leaves the parts there that were put before.
        def keep(kept: mutable KeptExperts&, learned: LearnedParts&, store: mutable PackageStore&, expert: ExpertNumber) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            requires expert.number >= 0
            if LearnedExperts::noted(&kept.objects, expert.number) is known:
                known.usize()
            else:
                object: usize = |kept, store|
                    if LearnedExperts::made(learned, expert) is made:
                        try keep_made(kept, learned, store, expert, made)
                    else:
                        get LearnedKeeper.bound(expert) else raise LearnedObjectError.Part(expert)
                NumberMaps::put(&kept.objects, expert.number, object.i64())
                object
