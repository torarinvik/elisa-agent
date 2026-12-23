"""
The objects packages are made of (THEORY §28, §29), read from their canonical encodings: experts, composites,
claims about other objects, and type constructors. `ArtifactObjects::read` refuses an object with a field too many,
too few or of another kind, so an object has one encoding: the one its reference was computed from.
"""
include "../abi/manifest.elisa"
include "./canonical.elisa.inc"

error ObjectError:
    # The bytes are not JSON in its canonical spelling.
    NotCanonical
    # A field is missing, unknown or of the wrong kind, or a type is not in canonical form.
    Fields

const enum ObjectKind of i8:
    Expert = 0
    Composite = 1
    Claim = 2
    Constructor = 3

struct ArtifactObject:
    kind: ObjectKind
    document: JsonDocument

# A type constructor as a contract uses it: its reference, and how many arguments it is applied to.
struct ConstructorUse:
    reference: sview
    arguments: i64

module ArtifactObjects:
    public:
        # `sha256:` and 64 lower-case hexadecimal digits.
        const ReferenceLength: usize = 71

        def is_reference(text: sview) -> bool can[Abort.Panic]:
            text.len == ReferenceLength.i64() and text[0:7] == "sha256:" and (all byte in text[7:] where CanonicalJson::nibble(byte) >= 0)

        # The object whose canonical encoding is `bytes`, which it borrows.
        def read(bytes: view[u8]) -> ArtifactObject error[ObjectError] can[Abort.Panic, Memory.Allocate]:
            document: JsonDocument =
                catch CanonicalJson::read(bytes):
                    document:
                        document
                    error reason:
                        raise ObjectError.NotCanonical
            kind: ObjectKind = try kind_of(&document)
            raise ObjectError.Fields if not well_formed(&document, kind)
            ArtifactObject{kind: kind, document: document}

        # The place of the field `name` of an object's outermost level; every object `read` returns has it.
        def field(object: ArtifactObject&, name: sview) -> usize can[Abort.Panic]:
            place: usize = get CanonicalJson::member(&object.document, 0, name) else 0
            assert place > 0
            place

        # The objects this one names in the order it names them: an expert's dependencies, a composite's members, what
        # a claim is about, or the constructors a constructor refines.
        def named(object: ArtifactObject&) -> darray[sview] can[Abort.Panic, Memory.Allocate]:
            match object.kind:
                ObjectKind.Expert: texts_under(&object.document, 0, "dependencies")
                ObjectKind.Composite: texts_under(&object.document, 0, "members")
                ObjectKind.Claim: [CanonicalJson::spelled(&object.document, field(object, "subject"))]
                ObjectKind.Constructor: texts_under(&object.document, 0, "refines")

        # Every use of a constructor object in the types of an object's contracts.
        def constructors(object: ArtifactObject&) -> darray[ConstructorUse] can[Abort.Panic, Memory.Allocate]:
            match object.kind:
                ObjectKind.Expert: uses_under(&object.document, field(object, "manifest"), "contract")
                ObjectKind.Composite: concat(uses_under(&object.document, 0, "exports"), uses_under(&object.document, 0, "requires"))
                ObjectKind.Claim: []
                ObjectKind.Constructor: []

        # Whether the effects this object declares include those that `member` declares. An object without a
        # declaration promises nothing; a constructor's upcasts have none.
        def covers(object: ArtifactObject&, member: ArtifactObject&) -> bool can[Abort.Panic, Memory.Allocate]:
            allowed: darray[sview] = get effects_of(object) else return true
            all effect in (get effects_of(member) else return false) where (any one in allowed where one == effect)

        # The uses in types, one after another with commas between them.
        def uses_in(text: sview) -> darray[ConstructorUse] can[Abort.Panic, Memory.Allocate]:
            [use_at(text, at, name_end(text, at)) for at in 0..<text.len if starts_reference(text, at)]

        # The digest of the bytes an expert's implementation loads, or null where it names none.
        def weights(expert: ArtifactObject&) -> sview? can[Abort.Panic]:
            place: usize = field(expert, "weights")
            return null if expert.document.nodes[place].shape != JsonShape.Text
            CanonicalJson::spelled(&expert.document, place)

        # Whether an expert's object says of it what a library says of itself. Entries are the library's own, and
        # a library cannot state witnesses or relevant inputs, so an object that does describes something else.
        def agrees(expert: ArtifactObject&, library: ExpertManifest) -> bool can[Abort.Panic, Memory.Allocate]:
            described(&expert.document, field(expert, "manifest"), library) and same_effects(effects_of(expert), library.effects)

    private:
        def described(document: JsonDocument&, place: usize, library: ExpertManifest) -> bool can[Abort.Panic, Memory.Allocate]:
            contract: usize = get CanonicalJson::member(document, place, "contract") else return false
            present(document, place, "witness") == 0
                and reads(document, place, "module_id", library.identity)
                and reads(document, place, "version", library.version)
                and CanonicalJson::number(document, get CanonicalJson::member(document, place, "cost") else return false) == library.costs.cost
                and texts_under(document, contract, "relevant").count == 0
                and same_goal(document, (get CanonicalJson::member(document, contract, "inputs") else return false), (get CanonicalJson::member(document, contract, "output") else return false), library.contract.inputs, library.contract.output)
                and same_slots(document, (get CanonicalJson::member(document, contract, "slots") else return false), library.contract.slots)
                and same_calls(document, (get CanonicalJson::member(document, place, "calls") else return false), library.costs.calls)
                and same_calls(document, (get CanonicalJson::member(document, place, "expected_calls") else return false), library.costs.expected)

        def reads(document: JsonDocument&, place: usize, name: sview, wanted: sview) -> bool can[Abort.Panic, Memory.Allocate]:
            CanonicalJson::text(document, get CanonicalJson::member(document, place, name) else return false)[:].sview() == wanted

        def same_goal(document: JsonDocument&, inputs: usize, output: usize, types: darray[sview], result: sview) -> bool can[Abort.Panic, Memory.Allocate]:
            found: darray[sview] = texts_at(document, inputs)
            CanonicalJson::spelled(document, output) == result and found.count == types.count and (all index in 0..<types.count where found[index] == types[index])

        def same_slots(document: JsonDocument&, place: usize, slots: darray[ManifestSlot]) -> bool can[Abort.Panic, Memory.Allocate]:
            found: darray[usize] = CanonicalJson::held(document, place)
            found.count == slots.count and (all index in 0..<slots.count where same_slot(document, CanonicalJson::held(document, found[index]), slots[index]))

        def same_slot(document: JsonDocument&, parts: darray[usize], slot: ManifestSlot) -> bool can[Abort.Panic, Memory.Allocate]:
            same_goal(document, parts[0], parts[1], slot.inputs, slot.output)

        # Null, where calls are not declared, is the same only as null.
        def same_calls(document: JsonDocument&, place: usize, calls: darray[ManifestCalls]?) -> bool can[Abort.Panic, Memory.Allocate]:
            declared: darray[ManifestCalls] = get calls else return document.nodes[place].shape == JsonShape.Null
            found: darray[usize] = CanonicalJson::held(document, place)
            document.nodes[place].shape != JsonShape.Null and found.count == declared.count and (all index in 0..<declared.count where same_call(document, CanonicalJson::held(document, found[index]), declared[index]))

        def same_call(document: JsonDocument&, counts: darray[usize], call: ManifestCalls) -> bool can[Abort.Panic, Memory.Allocate]:
            CanonicalJson::number(document, counts[0]) == call.fixed and CanonicalJson::number(document, counts[1]) == call.per_element

        # Whether two declarations name the same effects, or both leave them open.
        def same_effects(left: darray[sview]?, right: darray[sview]?) -> bool can[Abort.Panic]:
            first: darray[sview] = get left else return right is null
            second: darray[sview] = get right else return false
            (all effect in first where (any other in second where other == effect)) and (all effect in second where (any other in first where other == effect))

        def kind_of(document: JsonDocument&) -> ObjectKind error[ObjectError] can[Abort.Panic]:
            place: usize = get CanonicalJson::member(document, 0, "kind") else raise ObjectError.Fields
            raise ObjectError.Fields if document.nodes[place].shape != JsonShape.Text
            match CanonicalJson::spelled(document, place):
                "primitive": ObjectKind.Expert
                "composite": ObjectKind.Composite
                "attestation": ObjectKind.Claim
                "constructor": ObjectKind.Constructor
                _: raise ObjectError.Fields

        def well_formed(document: JsonDocument&, kind: ObjectKind) -> bool can[Abort.Panic, Memory.Allocate]:
            match kind:
                ObjectKind.Expert: expert(document)
                ObjectKind.Composite: composite(document)
                ObjectKind.Claim: claim(document)
                ObjectKind.Constructor: constructor(document)

        def expert(document: JsonDocument&) -> bool can[Abort.Panic, Memory.Allocate]:
            sized(document, 0, 6 + present(document, 0, "dependencies") + present(document, 0, "accounts_inside"))
                and has(document, 0, "entry", JsonShape.Text)
                and has(document, 0, "arguments", JsonShape.Object)
                and counted(document, 0, "size")
                and (has(document, 0, "weights", JsonShape.Null) or named_by(document, "weights"))
                and (present(document, 0, "accounts_inside") == 0 or confirmed(document, 0, "accounts_inside"))
                and (present(document, 0, "dependencies") == 0 or dependent(document))
                and manifest(document, get CanonicalJson::member(document, 0, "manifest") else return false)

        # Dependencies are listed only where there are any, and reach a loader under a name its arguments leave free.
        def dependent(document: JsonDocument&) -> bool can[Abort.Panic, Memory.Allocate]:
            arguments: usize = get CanonicalJson::member(document, 0, "arguments") else return false
            present(document, arguments, "dependencies") == 0 and references(document, "dependencies") and texts_under(document, 0, "dependencies").count > 0

        def composite(document: JsonDocument&) -> bool can[Abort.Panic, Memory.Allocate]:
            exports: usize = get CanonicalJson::member(document, 0, "exports") else return false
            required: usize = get CanonicalJson::member(document, 0, "requires") else return false
            sized(document, 0, 7)
                and has(document, 0, "name", JsonShape.Text)
                and has(document, 0, "version", JsonShape.Text)
                and references(document, "members")
                and slots(document, required)
                and effects(document, 0)
                and (document.nodes[exports].shape == JsonShape.Null or (listed(document, exports) and (all place in CanonicalJson::held(document, exports) where contract(document, place))))

        def claim(document: JsonDocument&) -> bool can[Abort.Panic]:
            sized(document, 0, 5 + present(document, 0, "signature"))
                and has(document, 0, "claim_kind", JsonShape.Text)
                and has(document, 0, "claim", JsonShape.Object)
                and has(document, 0, "issuer", JsonShape.Text)
                and named_by(document, "subject")
                and (present(document, 0, "signature") == 0 or has(document, 0, "signature", JsonShape.Text))

        def constructor(document: JsonDocument&) -> bool can[Abort.Panic, Memory.Allocate]:
            sized(document, 0, 6)
                and has(document, 0, "name", JsonShape.Text)
                and has(document, 0, "version", JsonShape.Text)
                and has(document, 0, "meaning", JsonShape.Text)
                and counted(document, 0, "arity")
                and references(document, "refines")

        def manifest(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            sized(document, place, 7 + present(document, place, "witness") + present(document, place, "witness_queries"))
                and has(document, place, "module_id", JsonShape.Text)
                and has(document, place, "version", JsonShape.Text)
                and numeric(document, get CanonicalJson::member(document, place, "cost") else return false)
                and calls(document, get CanonicalJson::member(document, place, "calls") else return false)
                and (has(document, place, "expected_calls", JsonShape.Null) or calls(document, get CanonicalJson::member(document, place, "expected_calls") else return false))
                and effects(document, place)
                and witnessed(document, place)
                and contract(document, get CanonicalJson::member(document, place, "contract") else return false)

        # A witness is named or absent, and only a named one says that it asks queries.
        def witnessed(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            return present(document, place, "witness_queries") == 0 if present(document, place, "witness") == 0
            witness: usize = get CanonicalJson::member(document, place, "witness") else return false
            document.nodes[witness].shape == JsonShape.Text and CanonicalJson::spelled(document, witness).len > 0 and (present(document, place, "witness_queries") == 0 or confirmed(document, place, "witness_queries"))

        def contract(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            inputs: usize = get CanonicalJson::member(document, place, "inputs") else return false
            output: usize = get CanonicalJson::member(document, place, "output") else return false
            required: usize = get CanonicalJson::member(document, place, "slots") else return false
            relevant: usize = get CanonicalJson::member(document, place, "relevant") else return false
            sized(document, place, 4) and types(document, inputs) and typed(document, output) and slots(document, required) and relevance(document, relevant, required)

        # Sub-goals, each a list of its input types and its output type.
        def slots(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and (all slot in CanonicalJson::held(document, place) where goal(document, slot))

        def goal(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            parts: darray[usize] = CanonicalJson::held(document, place)
            listed(document, place) and parts.count == 2 and types(document, parts[0]) and typed(document, parts[1])

        # For some of the slots, in order, positions among each one's inputs.
        def relevance(document: JsonDocument&, place: usize, required: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and relevant_to(document, CanonicalJson::held(document, place), CanonicalJson::held(document, required))

        def relevant_to(document: JsonDocument&, lists: darray[usize], goals: darray[usize]) -> bool can[Abort.Panic, Memory.Allocate]:
            lists.count <= goals.count and (all index in 0..<lists.count where positions(document, lists[index], CanonicalJson::held(document, goals[index] + 1).count))

        def positions(document: JsonDocument&, place: usize, inputs: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and (all position in CanonicalJson::held(document, place) where whole(document, position) and CanonicalJson::number(document, position) < inputs.f64())

        def types(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and (all one in CanonicalJson::held(document, place) where typed(document, one))

        def typed(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            document.nodes[place].shape == JsonShape.Text and Manifests::canonical_type(CanonicalJson::spelled(document, place))

        # A fixed count and a count per element for each slot.
        def calls(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and (all pair in CanonicalJson::held(document, place) where call(document, pair))

        def call(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            counts: darray[usize] = CanonicalJson::held(document, place)
            listed(document, place) and counts.count == 2 and numeric(document, counts[0]) and numeric(document, counts[1])

        # Undeclared, or a list in ascending order without repeats.
        def effects(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            declared: usize = get CanonicalJson::member(document, place, "effects") else return false
            document.nodes[declared].shape == JsonShape.Null or (texts(document, declared) and CanonicalJson::ascending(document, CanonicalJson::held(document, declared)))

        def references(document: JsonDocument&, name: sview) -> bool can[Abort.Panic, Memory.Allocate]:
            place: usize = get CanonicalJson::member(document, 0, name) else return false
            texts(document, place) and (all reference in texts_at(document, place) where is_reference(reference))

        # Whether the field `name` is a reference.
        def named_by(document: JsonDocument&, name: sview) -> bool can[Abort.Panic]:
            place: usize = get CanonicalJson::member(document, 0, name) else return false
            document.nodes[place].shape == JsonShape.Text and is_reference(CanonicalJson::spelled(document, place))

        def present(document: JsonDocument&, place: usize, name: sview) -> usize can[Abort.Panic]:
            0 if CanonicalJson::member(document, place, name) is null else 1

        def has(document: JsonDocument&, place: usize, name: sview, shape: JsonShape) -> bool can[Abort.Panic]:
            found: usize = get CanonicalJson::member(document, place, name) else return false
            document.nodes[found].shape == shape

        # Whether the object at `place` has exactly this many fields.
        def sized(document: JsonDocument&, place: usize, count: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            document.nodes[place].shape == JsonShape.Object and CanonicalJson::held(document, place).count == 2 * count

        # Whether a flag that is written only when it holds is true.
        def confirmed(document: JsonDocument&, place: usize, name: sview) -> bool can[Abort.Panic]:
            found: usize = get CanonicalJson::member(document, place, name) else return false
            document.bytes[document.nodes[found].start:document.nodes[found].end].sview() == "true"

        def listed(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            document.nodes[place].shape == JsonShape.List

        def numeric(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            document.nodes[place].shape == JsonShape.Whole or document.nodes[place].shape == JsonShape.Real

        # Whether the value at `place` is a whole number and not negative.
        def whole(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            document.nodes[place].shape == JsonShape.Whole and document.bytes[document.nodes[place].start] != 45

        def counted(document: JsonDocument&, place: usize, name: sview) -> bool can[Abort.Panic]:
            whole(document, get CanonicalJson::member(document, place, name) else return false)

        def texts(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            listed(document, place) and (all one in CanonicalJson::held(document, place) where document.nodes[one].shape == JsonShape.Text)

        def texts_at(document: JsonDocument&, place: usize) -> darray[sview] can[Abort.Panic, Memory.Allocate]:
            [CanonicalJson::spelled(document, one) for one in CanonicalJson::held(document, place)]

        # The texts listed in a field, or none where the field is absent.
        def texts_under(document: JsonDocument&, place: usize, name: sview) -> darray[sview] can[Abort.Panic, Memory.Allocate]:
            texts_at(document, get CanonicalJson::member(document, place, name) else return [])

        # The effects an object declares, or null where it leaves them open.
        def effects_of(object: ArtifactObject&) -> darray[sview]? can[Abort.Panic, Memory.Allocate]:
            return [] if object.kind == ObjectKind.Constructor
            holder: usize = field(object, "manifest") if object.kind == ObjectKind.Expert else 0
            return null if has(&object.document, holder, "effects", JsonShape.Null)
            texts_under(&object.document, holder, "effects")

        def concat(left: mutable darray[ConstructorUse], right: darray[ConstructorUse]) -> darray[ConstructorUse] can[Abort.Panic, Memory.Allocate]:
            left <- left.extend(right)
            left

        # The uses in every type under a field that holds contracts or slots. Its other texts are the fields' names.
        def uses_under(document: JsonDocument&, place: usize, name: sview) -> darray[ConstructorUse] can[Abort.Panic, Memory.Allocate]:
            top: usize = get CanonicalJson::member(document, place, name) else return []
            for one in top..<document.nodes[top].next |uses: mutable darray[ConstructorUse] = []| -> uses:
                uses.extend(uses_in(CanonicalJson::spelled(document, one))) if document.nodes[one].shape == JsonShape.Text

        def starts_reference(text: sview, at: i64) -> bool can[Abort.Panic]:
            text.len - at >= 7 and text[at:at + 7] == "sha256:" and (at == 0 or text[at - 1] == TypeBytes::Open or text[at - 1] == TypeBytes::Comma)

        def name_end(text: sview, at: i64) -> i64 can[Abort.Panic]:
            while end < text.len and TypeBytes::continues_name(text[end]) |end: mutable i64 = at| -> end:
                end <- end + 1

        # The use of the constructor named from `at` to `end`, whose arguments the commas of its own list part.
        def use_at(text: sview, at: i64, end: i64) -> ConstructorUse can[Abort.Panic]:
            return ConstructorUse{reference: text[at:end], arguments: 0} if end == text.len or text[end] != TypeBytes::Open
            for byte in text[end:] |arguments: mutable i64 = 1, depth: mutable i64 = 0| -> ConstructorUse{reference: text[at:end], arguments: arguments}:
                depth <- depth + (1 if byte == TypeBytes::Open else (-1 if byte == TypeBytes::Close else 0))
                break if depth == 0
                arguments <- arguments + 1 if depth == 1 and byte == TypeBytes::Comma
