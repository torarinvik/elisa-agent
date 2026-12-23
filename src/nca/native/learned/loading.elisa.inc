"""
Loads learned experts from the objects of a store (THEORY §36.11, §36.16, §36.34).

An object says how an expert is made, and that is all that is taken from it. What the expert may do and costs follows from the
experts that it is made of, whatever its manifest says.
"""
include "./spellings.elisa.inc"

struct LoadedExperts:
    # The expert of each object that was loaded, by its number in the store.
    experts: mutable NumberMap

module LearnedLoading:
    private:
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

        # What an entry makes, or null for one that makes no learned expert.
        def entry_of(name: sview) -> LearnedEntry?:
            return LearnedEntry.Decoder if name == "nca/decoder@1"
            return LearnedEntry.Composition if name == "nca/composition@1"
            return LearnedEntry.Joint if name == "nca/joint@1"
            return LearnedEntry.Correction if name == "nca/correction@1"
            return LearnedEntry.Regional if name == "nca/regional@1"
            return LearnedEntry.Policy if name == "nca/regional-policy@1"
            return LearnedEntry.Tree if name == "nca/tree@1"
            return LearnedEntry.Partition if name == "nca/partition@1"
            return LearnedEntry.Regions if name == "nca/regions@1"
            return LearnedEntry.Projection if name == "nca/projection@1"
            return LearnedEntry.Polynomial if name == "nca/polynomial@1"
            return LearnedEntry.Prototypes if name == "nca/prototypes@1"
            null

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
                    boundary: CanonicalValue = try Spellings::field(arguments, "boundary")
                    cuts: darray[f64] = [try Spellings::number(&boundary)]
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

        def load_learned(loaded: mutable LoadedExperts&, learned: mutable LearnedParts&, catalog: mutable CatalogState&, store: PackageStore&, value: CanonicalValue&, entry: LearnedEntry) -> ExpertNumber error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            arguments: CanonicalValue = try Spellings::field(value, "arguments")
            parts: darray[ExpertNumber] =
                for object in try dependencies(store, value) |parts: darray[ExpertNumber] = [], loaded, learned, catalog| -> parts:
                    parts.push(try load(loaded, learned, catalog, store, object))
            try only_experts(&arguments, parts.count)
            catch LearnedExperts::add(learned, catalog, try made(entry, &arguments, parts[:]), Price.Parts):
                expert: expert
                error reason: raise LearnedObjectError.Learned(reason)

    public:
        def nothing_loaded() -> LoadedExperts can[Memory.Allocate]:
            LoadedExperts{experts: NumberMaps::empty()}

        # Adds the expert that an object is, with all that it is made of, each once. Those that `loaded` knows are not added
        # again. An error leaves the parts there that were added before.
        def load(loaded: mutable LoadedExperts&, learned: mutable LearnedParts&, catalog: mutable CatalogState&, store: PackageStore&, object: usize) -> ExpertNumber error[LearnedObjectError] can[LearnedLoader, Abort.Panic, Memory.Allocate]:
            raise LearnedObjectError.Unknown(object) if object >= PackageStores::count(store)
            known: i64 = NumberMaps::found(&loaded.experts, object.i64(), -1)
            return ExpertNumber{number: known} if known >= 0
            value: CanonicalValue = CanonicalValue{spelling: PackageStores::encoding(store, object).clone()}
            name: darray[u8] =
                entry: CanonicalValue = get CanonicalValues::field(&value, "entry") else raise LearnedObjectError.Unknown(object)
                try Spellings::characters(&entry)
            expert: ExpertNumber = |loaded, learned, catalog|
                if entry_of(name[:].sview()) is entry:
                    try load_learned(loaded, learned, catalog, store, &value, entry)
                else:
                    get LearnedLoader.installed(object) else raise LearnedObjectError.Unknown(object)
            NumberMaps::put(&loaded.experts, object.i64(), expert.number)
            expert
