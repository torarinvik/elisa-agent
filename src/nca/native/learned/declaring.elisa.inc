"""
What the manifest of a learned expert says, from those of its parts (THEORY §20.3, §28.5, §36.34).
"""
include "./spellings.elisa.inc"

module Declarations:
    private:
        # What a manifest says of costs. Only how many slots it has is taken over from its contract.
        def costs_of(manifest: CanonicalValue&) -> ExpertManifest error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            slots: darray[ManifestSlot] =
                contract: CanonicalValue = try ProgramSpellings::field(manifest, "contract")
                nothing: darray[sview] = []
                [ManifestSlot{inputs: nothing, output: ""} for _ in (try ProgramSpellings::items(&contract, "slots"))]
            costs: ManifestCosts =
                cost: CanonicalValue = try ProgramSpellings::field(manifest, "cost")
                expected: CanonicalValue = try ProgramSpellings::field(manifest, "expected_calls")
                ManifestCosts{cost: try ProgramSpellings::number(&cost), calls: try calls_of(try ProgramSpellings::items(manifest, "calls")), expected: null if CanonicalValues::shape(&expected) == CanonicalShape.Nothing else (try calls_of(CanonicalValues::items(&expected)))}
            inputs: darray[sview] = []
            entries: darray[sview] = []
            ExpertManifest{identity: "", version: "", contract: ManifestContract{inputs: inputs, output: "", slots: slots}, costs: costs, effects: null, entries: entries}

        def calls_of(items: darray[CanonicalValue]) -> darray[ManifestCalls] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for item in items |calls: darray[ManifestCalls] = []| -> calls:
                counts: darray[f64] = try ProgramSpellings::numbers(&item)
                raise LearnedObjectError.Malformed if counts.count != 2
                calls.push(ManifestCalls{fixed: counts[0], per_element: counts[1]})

        def spelled_calls(calls: view[ManifestCalls]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            pairs: darray[CanonicalValue] = [ProgramSpellings::pair(try ProgramSpellings::real(call.fixed), try ProgramSpellings::real(call.per_element)) for call in calls]
            CanonicalValues::list(pairs[:])

        # Adds a text among others in ascending order, unless it is there.
        def entered(texts: darray[darray[u8]], text: darray[u8]) -> darray[darray[u8]] can[Abort.Panic, Memory.Allocate]:
            return texts if any known in texts where known[:].sview() == text[:].sview()
            ordered: mutable darray[darray[u8]] = [known.clone() for known in texts if CanonicalJson::before(known[:], text[:])]
            ordered.push(text.clone())
            ordered.extend([known.clone() for known in texts if CanonicalJson::before(text[:], known[:])])
            ordered

        # What any of the parts may do, or nothing where one does not say.
        def effects(manifests: view[CanonicalValue]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            for manifest in manifests |texts: darray[darray[u8]] = []| -> try listed_texts(texts[:]):
                declared: CanonicalValue = try ProgramSpellings::field(&manifest, "effects")
                return CanonicalValues::nothing() if CanonicalValues::shape(&declared) == CanonicalShape.Nothing
                for effect in CanonicalValues::items(&declared) |texts|:
                    texts <- entered(texts, try ProgramSpellings::characters(&effect))

        def listed_texts(texts: view[darray[u8]]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            values: darray[CanonicalValue] = [try ProgramSpellings::text(text[:].sview()) for text in texts]
            CanonicalValues::list(values[:])

    public:
        # The type of what an expert gives.
        def output(manifest: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue = try ProgramSpellings::field(manifest, "contract")
            try ProgramSpellings::field(&contract, "output")

        # What a part costs.
        def cost(manifest: CanonicalValue&) -> f64 error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            cost: CanonicalValue = try ProgramSpellings::field(manifest, "cost")
            try ProgramSpellings::number(&cost)

        # The contract of an expert, but with another type of what it gives.
        def giving(manifest: CanonicalValue&, output: CanonicalValue) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            contract: CanonicalValue = try ProgramSpellings::field(manifest, "contract")
            changes: darray[CanonicalField] = [CanonicalField{name: "output", value: output}]
            try ProgramSpellings::changed(&contract, changes[:])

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
            try ProgramSpellings::object(fields[:])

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
                CanonicalField{name: "cost", value: try ProgramSpellings::real(costs.cost)}, CanonicalField{name: "calls", value: try spelled_calls(costs.calls[:])},
                CanonicalField{name: "expected_calls", value: expected}, CanonicalField{name: "effects", value: try effects(manifests)}
            ]
