"""
What trusted issuers attest of an expert in the objects of a store (THEORY §30, §32): how it did on a benchmark, that it never
fails, or that its outputs were refuted. An issuer is believed by its name alone where the deployment says so, and else
only for what its key signed. Whoever asks says whether signatures of other schemes than `ed25519` are right.
"""
include "../packages/claims.elisa.inc"
include "../caching/value_digests.elisa.inc"
include "../public/evidence/evidence_types.elisa"
include "../retention/kept_evidence.elisa.inc"

# A program that knows schemes of signatures beside `ed25519`.
effect OtherSchemes:
    # Whether the signature is that of the message under the key.
    def verified(claim: SignedClaim&) -> bool

# For programs that know no others.
handler static NoOtherSchemes() for OtherSchemes:
    def verified(claim: SignedClaim&) -> bool:
        false

module AttestedClaims:
    public:
        # Whether an expert was right on each sample of a benchmark, or null where nobody trusted says.
        def outcomes(objects: view[ArtifactObject], identity: sview, benchmark: sview, trusted: TrustedIssuers) -> darray[bool]? error[AttestationError] can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            bits: darray[u8] = get (try spelled_outcomes(objects, identity, benchmark, trusted)) else return null
            [bit == 49 for bit in bits]

        # Whether an expert was right on each kept record that somebody trusted evaluated it on, each once, in the order they are
        # first named. Evaluations that name no records say nothing here.
        def on_records[@owner](objects: view[ArtifactObject], identity: sview, trusted: TrustedIssuers) -> darray[RecordOutcome] @owner error[AttestationError] can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            told, ends =
                for object in objects |told: mutable darray[RecordOutcome] = [], ends: mutable darray[i64] = []| -> (told, ends):
                    continue if not attests(&object, "evaluation", identity, trusted)
                    told.extend((try recorded(&object))[:])
                    ends.push(told.count.i64())
            numbers: darray[i64] = KeptEvidence::numbered([outcome.record for outcome in told][:])
            rows: darray[i64] = [0 for _ in ends]
            right: darray[u8] = [(1 if outcome.right else 0) for outcome in told]
            catch KeptEvidence::merged(Evaluations{routes: rows[:], ends: ends[:], records: numbers[:], right: right[:]}, 1, numbers[0:0], told.count.i64()):
                cases: [told[place] for place in cases.places]
                GateError.Disagree: raise AttestationError.Disagree
                error _: raise AttestationError.Records

        # The benchmark that kept records make: a digest of their references in order.
        def benchmark_of(records: view[sview]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            spelling: mutable darray[u8] = []
            _ = |spelling|
                ValueSpelling::list(&spelling, records.len)
                for record in records |spelling|:
                    ValueSpelling::text(&spelling, record[:])
            for byte in Sha256::digest(spelling[:])[:] |reference: mutable darray[u8] = "sha256:"[:].clone()| -> reference:
                reference.push(CanonicalJson::hexadecimal(byte / 16))
                reference.push(CanonicalJson::hexadecimal(byte % 16))

        # Whether somebody trusted attests that an expert never fails.
        def exact(objects: view[ArtifactObject], identity: sview, trusted: TrustedIssuers) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            any object in objects where attests(&object, "exact", identity, trusted)

        # Whether somebody trusted found an output of an expert that another run did not give.
        def refuted(objects: view[ArtifactObject], identity: sview, trusted: TrustedIssuers) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            any object in objects where attests(&object, "purity", identity, trusted) and mismatched(&object)

        # What each trusted claim of a kind says of an expert, in canonical JSON. One that names no identity is about the object
        # that is its subject, and not about an export of it.
        def said(objects: view[ArtifactObject], kind: sview, identity: sview, trusted: TrustedIssuers) -> darray[darray[u8]] can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            for object in objects |said: mutable darray[darray[u8]] = []| -> said:
                if attests(&object, kind, identity, trusted) or attests_subject(&object, kind, identity, trusted):
                    claim: JsonNode = object.document.nodes[ArtifactObjects::field(&object, "claim")]
                    said.push(object.document.bytes[claim.start:claim.end].clone())

        # The stored object that an identity names, up to its first `#`: the expert, or the composite that an export belongs to.
        def subject(identity: sview) -> sview can[Abort.Panic]:
            for place, byte in identity.enumerate():
                return identity[0:place] if byte == 35
            identity

    private:
        # The outcomes as their claim spells them, in 1 and 0. A claim that spells them otherwise says nothing.
        def spelled_outcomes(objects: view[ArtifactObject], identity: sview, benchmark: sview, trusted: TrustedIssuers) -> darray[u8]? error[AttestationError] can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            for object in objects |found: mutable darray[u8]? = null| -> found:
                continue if not attests(&object, "evaluation", identity, trusted) or not says(&object, "benchmark", benchmark)
                spelled: darray[u8] = get told(&object, "outcomes") else continue
                continue if any bit in spelled where bit != 48 and bit != 49
                if found is earlier:
                    raise AttestationError.Disagree if earlier[:].sview() != spelled[:].sview()
                else:
                    found <- spelled

        # Whether an object is a trusted claim of this kind about the expert.
        def attests(object: ArtifactObject&, kind: sview, identity: sview, trusted: TrustedIssuers) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            return false if object.kind != ObjectKind.Claim or not written(object, "claim_kind", kind) or not written(object, "subject", subject(identity))
            says(object, "identity", identity) and believes(object, trusted)

        def attests_subject(object: ArtifactObject&, kind: sview, identity: sview, trusted: TrustedIssuers) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            return false if object.kind != ObjectKind.Claim or not written(object, "claim_kind", kind) or not written(object, "subject", identity)
            claimed(object, "identity") == null and believes(object, trusted)

        def believes(claim: ArtifactObject&, trusted: TrustedIssuers) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            issuer: darray[u8] = CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, "issuer"))
            match trusted:
                TrustedIssuers.Named(names): any name in names where name == issuer[:].sview()
                TrustedIssuers.Signed(keys): (any key in keys where key == issuer[:].sview()) and signed(claim)

        def signed(claim: ArtifactObject&) -> bool can[OtherSchemes, Abort.Panic, Memory.Allocate]:
            known: SignedClaim = get SignedClaims::read_any(claim) else return false
            known.scheme[:].sview() == "ed25519" or OtherSchemes.verified(&known)

        # Whether a field of the claim itself is TEXT.
        def written(claim: ArtifactObject&, name: sview, text: sview) -> bool can[Abort.Panic, Memory.Allocate]:
            CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, name))[:].sview() == text

        # The place of what is claimed under a name.
        def claimed(claim: ArtifactObject&, name: sview) -> usize? can[Abort.Panic]:
            CanonicalJson::member(&claim.document, ArtifactObjects::field(claim, "claim"), name)

        def told(claim: ArtifactObject&, name: sview) -> darray[u8]? can[Abort.Panic, Memory.Allocate]:
            place: usize = get claimed(claim, name) else return null
            return null if claim.document.nodes[place].shape != JsonShape.Text
            CanonicalJson::text(&claim.document, place)

        def says(claim: ArtifactObject&, name: sview, text: sview) -> bool can[Abort.Panic, Memory.Allocate]:
            found: darray[u8] = get told(claim, name) else return false
            found[:].sview() == text

        # The outcomes of an evaluation on the records that it names, or none where it names no records.
        def recorded[@owner](claim: ArtifactObject&) -> darray[RecordOutcome] @owner error[AttestationError] can[Abort.Panic, Memory.Allocate]:
            records: darray[sview] =
                held: darray[usize] =
                    place: usize = get claimed(claim, "records") else return []
                    raise AttestationError.Records if claim.document.nodes[place].shape != JsonShape.List
                    CanonicalJson::held(&claim.document, place)
                raise AttestationError.Records if any one in held where claim.document.nodes[one].shape != JsonShape.Text
                [text_of(claim, one) for one in held]
            bits: darray[u8] = get told(claim, "outcomes") else raise AttestationError.Records
            raise AttestationError.Records if:
                records.count == 0 or bits.count != records.count or (any bit in bits where bit != 48 and bit != 49)
                not says(claim, "benchmark", benchmark_of(records[:])[:].sview())
            [RecordOutcome{record: record, right: bits[at] == 49} for at, record in records.enumerate()]

        def text_of[@owner](claim: ArtifactObject&, place: usize) -> sview @owner can[Abort.Panic, Memory.Allocate]:
            bytes: darray[u8] @owner = CanonicalJson::text(&claim.document, place)
            bytes[:].sview()

        def mismatched(claim: ArtifactObject&) -> bool can[Abort.Panic, Memory.Allocate]:
            place: usize = get claimed(claim, "mismatches") else return false
            (claim.document.nodes[place].shape == JsonShape.Whole or claim.document.nodes[place].shape == JsonShape.Real) and CanonicalJson::number(&claim.document, place) > 0.0
