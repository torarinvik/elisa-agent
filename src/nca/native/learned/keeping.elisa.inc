"""
Keeps learned experts as objects of a store (THEORY §36.11, §36.16, §36.34).
"""
include "./declaring.elisa.inc"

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
                pair: CanonicalValue = Spellings::pair(key, try spelled(label.target))
                keys <- inserted(keys, place, key.spelling)
                pairs <- inserted(pairs, place, pair)

        def inserted[T](items: darray[T], place: usize, item: T) -> darray[T] can[Abort.Panic, Memory.Allocate]:
            for at in 0..<items.count + 1 |longer: darray[T] = []| -> longer:
                longer <- longer.push(items[at] if at < place else (item if at == place else items[at - 1]))

        # The object of an expert, with what others say of it.
        def object_named(store: PackageStore&, expert: ExpertNumber, object: usize) -> NamedObject error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            raise LearnedObjectError.Part(expert) if object >= PackageStores::count(store)
            value: CanonicalValue = CanonicalValue{spelling: PackageStores::encoding(store, object).clone()}
            manifest: CanonicalValue = get CanonicalValues::field(&value, "manifest") else raise LearnedObjectError.Part(expert)
            NamedObject{object: object, reference: try Spellings::reference(&value), manifest: manifest}

        # A table that stands alone. Its input is of the type that `contract` says.
        def decoder(store: mutable PackageStore&, contract: CanonicalValue, declaration: LearnedDeclaration, labels: view[Keyed[ValueKey]], otherwise: ValueKey) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            fields: darray[CanonicalField] = [
                CanonicalField{name: "contract", value: contract}, CanonicalField{name: "table", value: try table(labels)},
                CanonicalField{name: "fallback", value: try spelled(otherwise)}, CanonicalField{name: "cost", value: declaration.overhead}
            ]
            arguments: CanonicalValue = try Spellings::object(fields[:])
            identity: CanonicalValue = try Spellings::identity("learned-decoder", &arguments)
            nothing: darray[CanonicalValue] = []
            declared: darray[CanonicalField] = [
                CanonicalField{name: "module_id", value: identity}, CanonicalField{name: "version", value: try Spellings::text("1")},
                CanonicalField{name: "contract", value: contract}, CanonicalField{name: "cost", value: declaration.overhead},
                CanonicalField{name: "calls", value: CanonicalValues::list(nothing[:])}, CanonicalField{name: "expected_calls", value: CanonicalValues::nothing()},
                CanonicalField{name: "effects", value: CanonicalValues::list(nothing[:])}
            ]
            changes: darray[CanonicalField] = [CanonicalField{name: "module_id", value: identity}]
            none: darray[NamedObject] = []
            try put_expert(store, try Spellings::object(declared[:]), "nca/decoder@1", try Spellings::changed(&arguments, changes[:]), declaration.size, none[:])

        # A head on what a feature says.
        def composition(store: mutable PackageStore&, parts: view[NamedObject], size: i64) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue = try Declarations::giving(&parts[0].manifest, try Declarations::output(&parts[1].manifest))
            manifest: CanonicalValue =
                fields: darray[CanonicalField] = (try Declarations::combined(manifests(parts)[:], 0.0, true)).push(CanonicalField{name: "contract", value: contract})
                try Spellings::changed(&parts[0].manifest, fields[:])
            made: darray[CanonicalField] = [CanonicalField{name: "contract", value: contract}, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "dependencies", value: references(parts)}]
            whole: CanonicalValue = try Spellings::object(made[:])
            known: CanonicalValue = try named(&manifest, try Spellings::identity("learned-composition", &whole))
            arguments: darray[CanonicalField] = [CanonicalField{name: "manifest", value: known}, CanonicalField{name: "indices", value: indices(parts)}]
            try put_expert(store, known, "nca/composition@1", try Spellings::object(arguments[:]), size, parts)

        def joint(store: mutable PackageStore&, parts: view[NamedObject], declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            fields: mutable darray[CanonicalField] = try Declarations::combined(manifests(parts)[:], try Spellings::number(&declaration.overhead), true)
            output: CanonicalValue =
                left: CanonicalValue = try Declarations::output(&parts[0].manifest)
                right: CanonicalValue = try Declarations::output(&parts[1].manifest)
                characters: mutable darray[u8] = "pair["[:].clone()
                characters.extend((try Spellings::characters(&left))[:])
                characters.push(','.u8())
                characters.extend((try Spellings::characters(&right))[:])
                characters.push(']'.u8())
                try Spellings::text(characters[:].sview())
            fields <- fields.push(CanonicalField{name: "contract", value: try Declarations::giving(&parts[0].manifest, output)}).push(CanonicalField{name: "version", value: try Spellings::text("1")})
            made: darray[CanonicalField] = [CanonicalField{name: "pair_cost", value: declaration.overhead}, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "dependencies", value: references(parts)}]
            whole: CanonicalValue = try Spellings::object(made[:])
            fields <- fields.push(CanonicalField{name: "module_id", value: try Spellings::identity("learned-joint", &whole)})
            known: CanonicalValue = try Spellings::object(fields[:])
            arguments: darray[CanonicalField] = [CanonicalField{name: "manifest", value: known}, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "pair_cost", value: declaration.overhead}]
            try put_expert(store, known, "nca/joint@1", try Spellings::object(arguments[:]), declaration.size, parts)

        # An expert that asks the first of its parts or something else: `arguments` are its own, without the manifest.
        def delegating(store: mutable PackageStore&, parts: view[NamedObject], declaration: LearnedDeclaration, name: sview, entry: sview, own: CanonicalField) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            fields: darray[CanonicalField] = [own, CanonicalField{name: "indices", value: indices(parts)}, CanonicalField{name: "cost", value: declaration.overhead}]
            arguments: CanonicalValue = try Spellings::object(fields[:])
            manifest: CanonicalValue =
                combined: darray[CanonicalField] = try Declarations::combined(manifests(parts)[:], try Spellings::number(&declaration.overhead), false)
                try Spellings::changed(&parts[0].manifest, combined[:])
            whole: CanonicalValue = try identified("parameters", arguments, parts)
            known: CanonicalValue = try named(&manifest, try Spellings::identity(name, &whole))
            try put_expert(store, known, entry, try with_manifest(arguments, known), declaration.size, parts)

        # What code an expert gives that measures and then encodes: the name and the meaning of its type, and the entry and the
        # parameters that make it.
        struct EncoderForm:
            name: sview
            entry: sview
            meaning: sview
            parameters: darray[CanonicalField]
            # Those parameters by which the type is known.
            typed: darray[CanonicalField]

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
                    EncoderForm{name: "learned-numeric-regions", entry: "nca/regions@1", meaning: "code is the count of boundaries at or below the observation", parameters: fields, typed: fields}
                LearnedWork.Projection(direction):
                    fields: darray[CanonicalField] = [CanonicalField{name: "direction", value: try Spellings::reals(direction[:])}]
                    EncoderForm{name: "learned-vector-projection", entry: "nca/projection@1", meaning: "dot product with direction", parameters: fields, typed: fields}
                LearnedWork.Nearest(dimension, centers):
                    fields: darray[CanonicalField] = [CanonicalField{name: "centers", value: try rows(centers[:], dimension)}]
                    EncoderForm{name: "learned-prototype-partition", entry: "nca/prototypes@1", meaning: "nearest Euclidean center; first center breaks ties", parameters: fields, typed: fields}
                LearnedWork.Products(dimension, degree, most):
                    typed: darray[CanonicalField] = [CanonicalField{name: "dimension", value: CanonicalValues::whole(dimension.i64())}, CanonicalField{name: "degree", value: CanonicalValues::whole(degree.i64())}]
                    count: i64 = max(1, try product_count(dimension, degree, most))
                    fields: darray[CanonicalField] = typed.clone().push(CanonicalField{name: "max_terms", value: CanonicalValues::whole(count)})
                    EncoderForm{name: "polynomial-lift", entry: "nca/polynomial@1", meaning: "nonconstant monomials by degree then coordinate index", parameters: fields, typed: typed}

        # Puts the type of what an encoder gives, and answers its reference.
        def put_type(store: mutable PackageStore&, form: EncoderForm, source: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            meaning: CanonicalValue =
                added: darray[CanonicalField] = [CanonicalField{name: "source", value: source}, CanonicalField{name: "meaning", value: try Spellings::text(form.meaning)}]
                whole: CanonicalValue = try Spellings::joined(form.typed[:], added[:])
                try Spellings::text(whole.spelling[:].sview())
            nothing: darray[CanonicalValue] = []
            fields: darray[CanonicalField] = [
                CanonicalField{name: "kind", value: try Spellings::text("constructor")}, CanonicalField{name: "name", value: try Spellings::text(form.name)},
                CanonicalField{name: "version", value: try Spellings::text("1")}, CanonicalField{name: "arity", value: CanonicalValues::whole(0)},
                CanonicalField{name: "meaning", value: meaning}, CanonicalField{name: "refines", value: CanonicalValues::list(nothing[:])}
            ]
            constructor: CanonicalValue = try Spellings::object(fields[:])
            _ = |store|
                try put(store, constructor)
            try Spellings::reference(&constructor)

        def encoder(store: mutable PackageStore&, measurement: view[NamedObject], form: EncoderForm, declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            constructor: CanonicalValue = try put_type(store, form, try Declarations::output(&measurement[0].manifest))
            overhead: f64 = try Spellings::number(&declaration.overhead)
            own: darray[CanonicalField] = [CanonicalField{name: "index", value: CanonicalValues::whole(0)}, CanonicalField{name: "cost", value: try Spellings::real(overhead)}]
            arguments: CanonicalValue = try Spellings::joined(form.parameters[:], own[:])
            manifest: CanonicalValue =
                output: CanonicalValue =
                    reference: darray[u8] = try Spellings::characters(&constructor)
                    none: darray[sview] = []
                    typed: darray[u8] = PackageObjects::type_of(reference[:].sview(), none[:])
                    try Spellings::text(typed[:].sview())
                cost: f64 = (try Declarations::cost(&measurement[0].manifest)) + overhead
                changes: darray[CanonicalField] = [CanonicalField{name: "contract", value: try Declarations::giving(&measurement[0].manifest, output)}, CanonicalField{name: "cost", value: try Spellings::real(cost)}]
                try Spellings::changed(&measurement[0].manifest, changes[:])
            made: darray[CanonicalField] = [CanonicalField{name: "parameters", value: arguments}, CanonicalField{name: "measurement", value: measurement[0].reference}, CanonicalField{name: "constructor", value: constructor}]
            whole: CanonicalValue = try Spellings::object(made[:])
            known: CanonicalValue = try named(&manifest, try Spellings::identity("learned-numeric", &whole))
            try put_expert(store, known, form.entry, try with_manifest(arguments, known), declaration.size, measurement)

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
            cost: f64 =
                costs: darray[f64] = [try Declarations::cost(&feature.manifest) for feature in features]
                (try Spellings::number(&declaration.overhead)) + LearnedExperts::tree_cost(costs[:], nodes)
            declared: mutable darray[CanonicalField] = [
                CanonicalField{name: "module_id", value: try Spellings::text("learned-feature-tree")}, CanonicalField{name: "version", value: try Spellings::text("1")},
                CanonicalField{name: "contract", value: declaration.contract}, CanonicalField{name: "cost", value: try Spellings::real(cost)}
            ]
            for field in try Declarations::combined(manifests(features)[:], 0.0, false) |declared|:
                declared <- declared.push(field) if field.name != "cost" else declared
            manifest: CanonicalValue = try Spellings::object(declared[:])
            values: darray[CanonicalValue] = [try node_value(expert, node) for node in nodes]
            own: darray[CanonicalField] = [CanonicalField{name: "manifest", value: manifest}, CanonicalField{name: "nodes", value: CanonicalValues::list(values[:])}, CanonicalField{name: "indices", value: indices(features)}]
            arguments: CanonicalValue = try Spellings::object(own[:])
            whole: CanonicalValue = try identified("model", arguments, features)
            known: CanonicalValue = try named(&manifest, try Spellings::identity("learned-tree", &whole))
            try put_expert(store, known, "nca/tree@1", try with_manifest(arguments, known), declaration.size, features)

        # The contract of a head for what an expert gives.
        def head_contract(source: CanonicalValue, output: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            inputs: darray[CanonicalValue] = [source]
            nothing: darray[CanonicalValue] = []
            fields: darray[CanonicalField] = [
                CanonicalField{name: "inputs", value: CanonicalValues::list(inputs[:])}, CanonicalField{name: "output", value: output},
                CanonicalField{name: "slots", value: CanonicalValues::list(nothing[:])}, CanonicalField{name: "relevant", value: CanonicalValues::list(nothing[:])}
            ]
            try Spellings::object(fields[:])

        def measured(store: mutable PackageStore&, expert: ExpertNumber, measurement: NamedObject, work: LearnedWork, declaration: LearnedDeclaration) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            if work is LearnedWork.Table(labels, otherwise):
                contract: CanonicalValue = try head_contract(try Declarations::output(&measurement.manifest), try Spellings::field(&declaration.contract, "output"))
                head: usize = try decoder(store, contract, declaration, labels[:], otherwise)
                both: darray[NamedObject] = [measurement, try object_named(store, expert, head)]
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
                    try delegating(store, parts[:], declaration, "learned-correction", "nca/correction@1", CanonicalField{name: "table", value: try table(labels[:])})
                Learned.Regional(incumbent, feature, regions):
                    keys: darray[CanonicalValue] = [try spelled(region.key) for region in regions]
                    try delegating(store, parts[:], declaration, "learned-regional", "nca/regional-policy@1", CanonicalField{name: "keys", value: CanonicalValues::list(keys[:])})
                Learned.Tree(features, nodes): try tree(store, expert, parts[:], nodes[:], declaration)

    public:
        def nothing_kept() -> KeptExperts can[Memory.Allocate]:
            KeptExperts{objects: NumberMaps::empty()}

        # Puts an expert into the store with all that it is made of, each once, and gives the number of its object. What `kept`
        # knows is not put again. An error leaves the parts there that were put before.
        def keep(kept: mutable KeptExperts&, learned: LearnedParts&, store: mutable PackageStore&, expert: ExpertNumber) -> usize error[LearnedObjectError] can[LearnedKeeper, Abort.Panic, Memory.Allocate]:
            requires expert.number >= 0
            known: i64 = NumberMaps::found(&kept.objects, expert.number, -1)
            return known.usize() if known >= 0
            object: usize = |kept, store|
                if LearnedExperts::made(learned, expert) is made:
                    try keep_made(kept, learned, store, expert, made)
                else:
                    get LearnedKeeper.bound(expert) else raise LearnedObjectError.Part(expert)
            NumberMaps::put(&kept.objects, expert.number, object.i64())
            object
