"""
What trusted issuers attest of an expert in a folder of objects (THEORY §30, §32): how it did on a benchmark, that it never
fails, or that its outputs were refuted. An issuer is believed by its name alone where the deployment says so, and else
only for what its key signed. Signatures of other schemes than `ed25519` are not believed here.
"""
include "../packages/claims.elisa.inc"

error EvaluationError:
    # Trusted evaluations of one expert on one benchmark differ.
    Disagree
    # The folder could not be read, or holds what no store writes.
    Folder

# Whom to believe: their names, each ended by nought, and whether they must have signed.
struct Believed:
    issuers: view[u8]
    signed: bool

module Evaluations:
    public:
        # Whether an expert was right on each sample of a benchmark, spelled in 1 and 0, or null where nobody believed says.
        def outcomes(folder: view[u8], identity: view[u8], benchmark: view[u8], believed: Believed) -> darray[u8]? error[EvaluationError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(folder) else raise EvaluationError.Folder
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored) else raise EvaluationError.Folder
            for object in objects |found: mutable darray[u8]? = null| -> found:
                continue if not attests(&object, "evaluation", identity, believed) or not says(&object, "benchmark", benchmark)
                spelled: darray[u8] = get told(&object, "outcomes") else continue
                if found is earlier:
                    raise EvaluationError.Disagree if earlier[:].sview() != spelled[:].sview()
                else:
                    found <- spelled

        # Whether somebody believed attests that an expert never fails.
        def exact(folder: view[u8], identity: view[u8], believed: Believed) -> bool error[EvaluationError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(folder) else raise EvaluationError.Folder
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored) else raise EvaluationError.Folder
            any object in objects where attests(&object, "exact", identity, believed)

        # Whether somebody believed found an output of an expert that another run did not give.
        def refuted(folder: view[u8], identity: view[u8], believed: Believed) -> bool error[EvaluationError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(folder) else raise EvaluationError.Folder
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored) else raise EvaluationError.Folder
            any object in objects where attests(&object, "purity", identity, believed) and mismatched(&object)

    private:
        # Whether OBJECT is a believed claim of KIND about the expert. The claim is about the stored object that the
        # identity names up to its first `#`.
        def attests(object: ArtifactObject&, kind: sview, identity: view[u8], believed: Believed) -> bool can[Abort.Panic, Memory.Allocate]:
            return false if object.kind != ObjectKind.Claim or not written(object, "claim_kind", kind[:]) or not written(object, "subject", before_mark(identity))
            says(object, "identity", identity) and believes(object, believed)

        def believes(claim: ArtifactObject&, believed: Believed) -> bool can[Abort.Panic, Memory.Allocate]:
            if believed.signed:
                known: SignedClaim = get SignedClaims::read(claim, believed.issuers) else return false
                known.scheme[:].sview() == "ed25519"
            else:
                issuer: darray[u8] = CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, "issuer"))
                SignedClaims::listed(believed.issuers, issuer[:])

        def before_mark(identity: view[u8]) -> view[u8] can[Abort.Panic]:
            length: usize =
                while place < identity.len |place: mutable usize = 0| -> place:
                    break if identity[place] == 35
                    place <- place + 1
            identity[0:length]

        # Whether a field of the claim itself is TEXT.
        def written(claim: ArtifactObject&, name: sview, text: view[u8]) -> bool can[Abort.Panic, Memory.Allocate]:
            CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, name))[:].sview() == text.sview()

        # The place of what is claimed under a name.
        def claimed(claim: ArtifactObject&, name: sview) -> usize? can[Abort.Panic]:
            CanonicalJson::member(&claim.document, ArtifactObjects::field(claim, "claim"), name)

        def told(claim: ArtifactObject&, name: sview) -> darray[u8]? can[Abort.Panic, Memory.Allocate]:
            place: usize = get claimed(claim, name) else return null
            return null if claim.document.nodes[place].shape != JsonShape.Text
            CanonicalJson::text(&claim.document, place)

        def says(claim: ArtifactObject&, name: sview, text: view[u8]) -> bool can[Abort.Panic, Memory.Allocate]:
            found: darray[u8] = get told(claim, name) else return false
            found[:].sview() == text.sview()

        def mismatched(claim: ArtifactObject&) -> bool can[Abort.Panic, Memory.Allocate]:
            place: usize = get claimed(claim, "mismatches") else return false
            (claim.document.nodes[place].shape == JsonShape.Whole or claim.document.nodes[place].shape == JsonShape.Real) and CanonicalJson::number(&claim.document, place) > 0.0
