"""
What the manifest of a learned expert says, from those of its parts (THEORY §20.3, §28.5, §36.34).
"""
include "./spellings.elisa.inc"

module Declarations:
    private:
        # What a manifest says of costs. Only how many slots it has is taken over from its contract.
        def costs_of(manifest: CanonicalValue&) -> ExpertManifest error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            slots: darray[ManifestSlot] =
                contract: CanonicalValue = try Spellings::field(manifest, "contract")
                nothing: darray[sview] = []
                [ManifestSlot{inputs: nothing, output: ""} for _ in (try Spellings::items(&contract, "slots"))]
            costs: ManifestCosts =
                cost: CanonicalValue = try Spellings::field(manifest, "cost")
                expected: CanonicalValue = try Spellings::field(manifest, "expected_calls")
                ManifestCosts{cost: try Spellings::number(&cost), calls: try calls_of(try Spellings::items(manifest, "calls")), expected: null if CanonicalValues::shape(&expected) == CanonicalShape.Nothing else (try calls_of(CanonicalValues::items(&expected)))}
            inputs: darray[sview] = []
            entries: darray[sview] = []
            ExpertManifest{identity: "", version: "", contract: ManifestContract{inputs: inputs, output: "", slots: slots}, costs: costs, effects: null, entries: entries}

        def calls_of(items: darray[CanonicalValue]) -> darray[ManifestCalls] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for item in items |calls: darray[ManifestCalls] = []| -> calls:
                counts: darray[f64] = try Spellings::numbers(&item)
                raise LearnedObjectError.Malformed if counts.count != 2
                calls.push(ManifestCalls{fixed: counts[0], per_element: counts[1]})

        def spelled_calls(calls: view[ManifestCalls]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            pairs: darray[CanonicalValue] = [Spellings::pair(try Spellings::real(call.fixed), try Spellings::real(call.per_element)) for call in calls]
            CanonicalValues::list(pairs[:])

        def comes_before(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            place: usize =
                while place < left.len and place < right.len and left[place] == right[place] |place: usize = 0| -> place:
                    place <- place + 1
            place < right.len and (place == left.len or left[place] < right[place])

        # Adds a text among others in ascending order, unless it is there.
        def entered(texts: darray[darray[u8]], text: darray[u8]) -> darray[darray[u8]] can[Abort.Panic, Memory.Allocate]:
            return texts if any known in texts where known[:].sview() == text[:].sview()
            smaller: darray[darray[u8]] = [known.clone() for known in texts if comes_before(known[:], text[:])]
            greater: darray[darray[u8]] = [known.clone() for known in texts if comes_before(text[:], known[:])]
            for each in greater |all_texts: darray[darray[u8]] = smaller.push(text.clone())| -> all_texts:
                all_texts.push(each.clone())

        # What any of the parts may do, or nothing where one does not say.
        def effects(manifests: view[CanonicalValue]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for manifest in manifests |texts: darray[darray[u8]] = []| -> try listed_texts(texts[:]):
                declared: CanonicalValue = try Spellings::field(&manifest, "effects")
                return CanonicalValues::nothing() if CanonicalValues::shape(&declared) == CanonicalShape.Nothing
                for effect in CanonicalValues::items(&declared) |texts|:
                    texts <- entered(texts, try Spellings::characters(&effect))

        def listed_texts(texts: view[darray[u8]]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            values: darray[CanonicalValue] = [try Spellings::text(text[:].sview()) for text in texts]
            CanonicalValues::list(values[:])

    public:
        # The type of what an expert gives.
        def output(manifest: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue = try Spellings::field(manifest, "contract")
            try Spellings::field(&contract, "output")

        # What a part costs.
        def cost(manifest: CanonicalValue&) -> f64 error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            cost: CanonicalValue = try Spellings::field(manifest, "cost")
            try Spellings::number(&cost)

        # The contract of an expert, but with another type of what it gives.
        def giving(manifest: CanonicalValue&, output: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue = try Spellings::field(manifest, "contract")
            changes: darray[CanonicalField] = [CanonicalField{name: "output", value: output}]
            try Spellings::changed(&contract, changes[:])

        # The contract of an expert that takes one value and has no slots.
        def for_one(source: CanonicalValue, output: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            inputs: darray[CanonicalValue] = [source]
            try for_all(inputs[:], output)

        # The same for one that takes several.
        def for_all(inputs: view[CanonicalValue], output: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            nothing: darray[CanonicalValue] = []
            fields: darray[CanonicalField] = [
                CanonicalField{name: "inputs", value: CanonicalValues::list(inputs)}, CanonicalField{name: "output", value: output},
                CanonicalField{name: "slots", value: CanonicalValues::list(nothing[:])}, CanonicalField{name: "relevant", value: CanonicalValues::list(nothing[:])}
            ]
            try Spellings::object(fields[:])

        # The fields of a manifest that say what an expert costs and does that runs each of these once and spends `overhead`
        # besides. Expected calls are left out where the whole asks only some of its parts.
        def combined(manifests: view[CanonicalValue], overhead: f64, expecting: bool) -> darray[CanonicalField] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            costs: ManifestCosts =
                parts: darray[ExpertManifest] = [try costs_of(&manifest) for manifest in manifests]
                slots: usize = (max(most, part.contract.slots.count) for part in parts with most: usize = 0)
                raise LearnedObjectError.Malformed if any part in parts where part.contract.slots.count != 0 and part.contract.slots.count != slots
                CombinedExperts::costs(parts[:], slots, overhead)
            expected: CanonicalValue =
                if costs.expected is calls and expecting and calls.count > 0:
                    try spelled_calls(calls[:])
                else:
                    CanonicalValues::nothing()
            [
                CanonicalField{name: "cost", value: try Spellings::real(costs.cost)}, CanonicalField{name: "calls", value: try spelled_calls(costs.calls[:])},
                CanonicalField{name: "expected_calls", value: expected}, CanonicalField{name: "effects", value: try effects(manifests)}
            ]
