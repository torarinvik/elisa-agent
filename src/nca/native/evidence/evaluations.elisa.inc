"""
What trusted issuers attest of an expert in the objects of a store (THEORY §30, §32): how it did on a benchmark, that it never
fails, or that its outputs were refuted. An issuer is believed by its name alone where the deployment says so, and else
only for what its key signed. Signatures of other schemes than `ed25519` are not believed here.
"""
include "../packages/claims.elisa.inc"
include "../public/evidence/evidence_types.elisa"

module Evaluations:
    public:
        # Whether an expert was right on each sample of a benchmark, or null where nobody trusted says.
        def outcomes(objects: view[ArtifactObject], identity: sview, benchmark: sview, trusted: TrustedIssuers) -> darray[bool]? error[AttestationError] can[Abort.Panic, Memory.Allocate]:
            bits: darray[u8] = get (try spelled_outcomes(objects, identity, benchmark, trusted)) else return null
            [bit == 49 for bit in bits]

        # Whether somebody trusted attests that an expert never fails.
        def exact(objects: view[ArtifactObject], identity: sview, trusted: TrustedIssuers) -> bool can[Abort.Panic, Memory.Allocate]:
            any object in objects where attests(&object, "exact", identity, trusted)

        # Whether somebody trusted found an output of an expert that another run did not give.
        def refuted(objects: view[ArtifactObject], identity: sview, trusted: TrustedIssuers) -> bool can[Abort.Panic, Memory.Allocate]:
            any object in objects where attests(&object, "purity", identity, trusted) and mismatched(&object)

        # The stored object that an identity names, up to its first `#`: the expert, or the composite that an export belongs to.
        def subject(identity: sview) -> sview can[Abort.Panic]:
            for place, byte in identity.enumerate():
                return identity[0:place] if byte == 35
            identity

    private:
        # The outcomes as their claim spells them, in 1 and 0.
        def spelled_outcomes(objects: view[ArtifactObject], identity: sview, benchmark: sview, trusted: TrustedIssuers) -> darray[u8]? error[AttestationError] can[Abort.Panic, Memory.Allocate]:
            for object in objects |found: mutable darray[u8]? = null| -> found:
                continue if not attests(&object, "evaluation", identity, trusted) or not says(&object, "benchmark", benchmark)
                spelled: darray[u8] = get told(&object, "outcomes") else continue
                if found is earlier:
                    raise AttestationError.Disagree if earlier[:].sview() != spelled[:].sview()
                else:
                    found <- spelled

        # Whether an object is a trusted claim of this kind about the expert.
        def attests(object: ArtifactObject&, kind: sview, identity: sview, trusted: TrustedIssuers) -> bool can[Abort.Panic, Memory.Allocate]:
            return false if object.kind != ObjectKind.Claim or not written(object, "claim_kind", kind) or not written(object, "subject", subject(identity))
            says(object, "identity", identity) and believes(object, trusted)

        def believes(claim: ArtifactObject&, trusted: TrustedIssuers) -> bool can[Abort.Panic, Memory.Allocate]:
            issuer: darray[u8] = CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, "issuer"))
            match trusted:
                TrustedIssuers.Named(names): any name in names where name == issuer[:].sview()
                TrustedIssuers.Signed(keys): (any key in keys where key == issuer[:].sview()) and signed(claim)

        def signed(claim: ArtifactObject&) -> bool can[Abort.Panic, Memory.Allocate]:
            known: SignedClaim = get SignedClaims::read_any(claim) else return false
            known.scheme[:].sview() == "ed25519"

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

        def mismatched(claim: ArtifactObject&) -> bool can[Abort.Panic, Memory.Allocate]:
            place: usize = get claimed(claim, "mismatches") else return false
            (claim.document.nodes[place].shape == JsonShape.Whole or claim.document.nodes[place].shape == JsonShape.Real) and CanonicalJson::number(&claim.document, place) > 0.0
