"""
Loads learned experts from the objects of a store (THEORY §36.11, §36.16, §36.34).

An object says how an expert is made. What the expert takes, gives, costs and may do follows from the experts that it is made of,
and an object whose manifest says something else is refused.
"""
include "./deriving.elisa.inc"

struct LoadedExperts:
    # The expert of each object that was loaded, by its number in the store.
    experts: mutable NumberMap

module LearnedLoading:
    private:
        def keyed(value: CanonicalValue) -> ValueKey error[LearnedObjectError] can[LearnedLoader]:
            get LearnedLoader.keyed(value) else raise LearnedObjectError.Value

        def labels(pairs: view[CanonicalValue]) -> darray[Keyed[ValueKey]] error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            for pair in pairs |labels: darray[Keyed[ValueKey]] = []| -> labels:
                both: darray[CanonicalValue] = try Spellings::halves(&pair)
                labels.push(Keyed[ValueKey]{key: try keyed(both[0]), target: try keyed(both[1])})

        def counted(arguments: CanonicalValue&, name: sview) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            value: CanonicalValue = try Spellings::field(arguments, name)
            try Spellings::count(&value)

        def reals(arguments: CanonicalValue&, name: sview) -> darray[f64] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            value: CanonicalValue = try Spellings::field(arguments, name)
            try Spellings::numbers(&value)

        # Centers of the same length, end to end.
        def nearest(rows: view[CanonicalValue]) -> LearnedWork error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for row in rows |centers: darray[f64] = [], dimension: usize = 0| -> LearnedWork.Nearest(dimension, centers):
                center: darray[f64] = try Spellings::numbers(&row)
                raise LearnedObjectError.Malformed if centers.count > 0 and center.count != dimension
                centers.extend(center[:])
                dimension <- center.count

        def node(value: CanonicalValue&) -> DecisionNode error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            answer: NodeAnswer = NodeAnswer.Label(try keyed(try Spellings::field(value, "chosen")))
            children: darray[Keyed[usize]] =
                for pair in try Spellings::items(value, "children") |children: darray[Keyed[usize]] = []| -> children:
                    both: darray[CanonicalValue] = try Spellings::halves(&pair)
                    children.push(Keyed[usize]{key: try keyed(both[0]), target: try Spellings::count(&both[1])})
            feature: CanonicalValue = try Spellings::field(value, "feature")
            if CanonicalValues::shape(&feature) == CanonicalShape.Nothing:
                raise LearnedObjectError.Malformed if children.count > 0
                DecisionNode.Gives(answer)
            else:
                DecisionNode.Asks(try Spellings::count(&feature), answer, children)

        def needing(parts: view[ExpertNumber], count: usize) -> void error[LearnedObjectError]:
            raise LearnedObjectError.Malformed if parts.len != count

        # How an expert is made. The first of its parts are those that its entry names.
        def made(entry: LearnedEntry, arguments: CanonicalValue&, parts: view[ExpertNumber]) -> Learned error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            match entry:
                LearnedEntry.Decoder:
                    try needing(parts, 0)
                    Learned.Applied(LearnedWork.Table(try labels((try Spellings::items(arguments, "table"))[:]), try keyed(try Spellings::field(arguments, "fallback"))))
                LearnedEntry.Composition:
                    try needing(parts, 2)
                    Learned.Decoded(parts[0], parts[1])
                LearnedEntry.Joint:
                    try needing(parts, 2)
                    Learned.Joint(parts[0], parts[1])
                LearnedEntry.Correction:
                    try needing(parts, 2)
                    Learned.Corrected(parts[0], parts[1], try labels((try Spellings::items(arguments, "table"))[:]))
                LearnedEntry.Regional:
                    try needing(parts, 3)
                    only: darray[Keyed[ExpertNumber]] = [Keyed[ExpertNumber]{key: try keyed(try Spellings::field(arguments, "key")), target: parts[2]}]
                    Learned.Regional(parts[0], parts[1], only)
                LearnedEntry.Policy:
                    keys: darray[CanonicalValue] = try Spellings::items(arguments, "keys")
                    try needing(parts, keys.count + 2)
                    regions: darray[Keyed[ExpertNumber]] = [Keyed[ExpertNumber]{key: try keyed(key), target: parts[place + 2]} for place, key in keys.enumerate()]
                    Learned.Regional(parts[0], parts[1], regions)
                LearnedEntry.Tree:
                    nodes: darray[DecisionNode] = [try node(&value) for value in try Spellings::items(arguments, "nodes")]
                    Learned.Tree(parts.clone(), nodes)
                _:
                    try needing(parts, 1)
                    Learned.Measured(parts[0], try encoding(entry, arguments))

        def encoding(entry: LearnedEntry, arguments: CanonicalValue&) -> LearnedWork error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            match entry:
                LearnedEntry.Partition:
                    cuts: darray[f64] =
                        boundary: CanonicalValue = try Spellings::field(arguments, "boundary")
                        [try Spellings::number(&boundary)]
                    LearnedWork.Cuts(cuts)
                LearnedEntry.Regions: LearnedWork.Cuts(try reals(arguments, "boundaries"))
                LearnedEntry.Projection: LearnedWork.Projection(try reals(arguments, "direction"))
                LearnedEntry.Polynomial:
                    dimension: usize = try counted(arguments, "dimension")
                    degree: usize = try counted(arguments, "degree")
                    most: usize = try counted(arguments, "max_terms")
                    LearnedWork.Products(dimension, degree, most)
                _: try nearest((try Spellings::items(arguments, "centers"))[:])

        # That an object names the only expert of each object that it depends on.
        def only_experts(arguments: CanonicalValue&, dependencies: usize) -> void error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            if CanonicalValues::field(arguments, "index") is index:
                raise LearnedObjectError.Malformed if dependencies != 1 or (try Spellings::count(&index)) != 0
            elif CanonicalValues::field(arguments, "indices") is indices:
                places: darray[CanonicalValue] = CanonicalValues::items(&indices)
                raise LearnedObjectError.Malformed if places.count != dependencies
                for place in places:
                    raise LearnedObjectError.Malformed if (try Spellings::count(&place)) != 0
            else:
                raise LearnedObjectError.Malformed if dependencies != 0

        # The objects that an expert depends on.
        def dependencies(store: PackageStore&, value: CanonicalValue&) -> darray[usize] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            references: CanonicalValue = get CanonicalValues::field(value, "dependencies") else return []
            for reference in CanonicalValues::items(&references) |objects: darray[usize] = []| -> objects:
                characters: darray[u8] = try Spellings::characters(&reference)
                objects.push(get PackageStores::find(store, characters[:].sview()) else raise LearnedObjectError.Malformed)

        def load_learned(loaded: mutable LoadedExperts&, learned: mutable LearnedParts&, catalog: mutable CatalogState&, store: PackageStore&, object: usize, value: CanonicalValue&, entry: LearnedEntry) -> ExpertNumber error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue = try Spellings::field(value, "arguments")
            expert: Learned = |loaded, learned, catalog|
                objects: darray[usize] = try dependencies(store, value)
                try only_experts(&arguments, objects.count)
                parts: darray[ExpertNumber] =
                    for part in objects |parts: darray[ExpertNumber] = [], loaded, learned, catalog| -> parts:
                        parts.push(try load(loaded, learned, catalog, store, part))
                expert: Learned = try made(entry, &arguments, parts[:])
                try following(store, object, value, entry, &arguments, objects[:], expert)
            cost: f64 =
                manifest: CanonicalValue = try Spellings::field(value, "manifest")
                try Declarations::cost(&manifest)
            catch LearnedExperts::add(learned, catalog, expert, Price.Whole(cost)):
                number: number
                error reason: raise LearnedObjectError.Learned(reason)

        # The expert, if the manifest of its object says what follows from the experts that it is made of.
        def following(store: PackageStore&, object: usize, value: CanonicalValue&, entry: LearnedEntry, arguments: CanonicalValue&, parts: view[usize], expert: Learned) -> Learned error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            agrees: bool =
                manifests: darray[CanonicalValue] = [try manifest_of(store, part) for part in parts]
                try DerivedManifests::agrees(value, entry, arguments, manifests[:], expert)
            expert if agrees else raise LearnedObjectError.Declared(object)

        def manifest_of(store: PackageStore&, object: usize) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            value: CanonicalValue = CanonicalValue{spelling: PackageStores::encoding(store, object).clone()}
            try Spellings::field(&value, "manifest")

    public:
        def nothing_loaded() -> LoadedExperts can[Memory.Allocate]:
            LoadedExperts{experts: NumberMaps::empty()}

        # Adds the expert that an object is, with all that it is made of, each once. Those that `loaded` knows are not added
        # again. A run of it is one call at the cost that it declares, whatever happens inside. An error leaves the parts there
        # that were added before.
        def load(loaded: mutable LoadedExperts&, learned: mutable LearnedParts&, catalog: mutable CatalogState&, store: PackageStore&, object: usize) -> ExpertNumber error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            raise LearnedObjectError.Unknown(object) if object >= PackageStores::count(store)
            if LearnedExperts::noted(&loaded.experts, object.i64()) is known:
                ExpertNumber{number: known}
            else:
                value: CanonicalValue = CanonicalValue{spelling: PackageStores::encoding(store, object).clone()}
                name: darray[u8] =
                    entry: CanonicalValue = get CanonicalValues::field(&value, "entry") else raise LearnedObjectError.Unknown(object)
                    try Spellings::characters(&entry)
                expert: ExpertNumber = |loaded, learned, catalog|
                    if LearnedEntries::of(name[:].sview()) is entry:
                        try load_learned(loaded, learned, catalog, store, object, &value, entry)
                    else:
                        get LearnedLoader.installed(object) else raise LearnedObjectError.Unknown(object)
                NumberMaps::put(&loaded.experts, object.i64(), expert.number)
                expert
