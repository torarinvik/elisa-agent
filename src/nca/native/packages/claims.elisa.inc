"""
Signed claims about packages and whom a deployment believes (THEORY §32). A claim's issuer is a public key written
`scheme:key`, and its signature signs the claim's encoding without the signature.

This module says whether a claim names someone the deployment trusts, and what they must have signed. It checks the
signatures of the scheme `ed25519` itself, and leaves those of any other scheme to the caller.
"""
include "std:ed25519.elisa"
include "./store.elisa.inc"

# A claim that is believed if, and only if, `signature` signs `message` under the public `key` of `scheme`, which is
# known already where the scheme is `ed25519`.
struct SignedClaim:
    scheme: darray[u8]
    key: darray[u8]
    message: darray[u8]
    signature: darray[u8]

module SignedClaims:
    public:
        # What must hold for a claim to be believed, or null where nothing would make it so: none of the
        # nought-terminated `issuers` made it, its key or its signature is absent or not hexadecimal, or the signature
        # is of the scheme `ed25519` and wrong.
        def read(claim: ArtifactObject&, issuers: view[u8]) -> SignedClaim? can[Abort.Panic, Memory.Allocate]:
            requires claim.kind == ObjectKind.Claim
            read_any(claim) if listed(issuers, CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, "issuer"))[:]) else null

        # The same whoever made the claim.
        def read_any(claim: ArtifactObject&) -> SignedClaim? can[Abort.Panic, Memory.Allocate]:
            requires claim.kind == ObjectKind.Claim
            signed: SignedClaim =
                place: usize = get CanonicalJson::member(&claim.document, 0, "signature") else return null
                issuer: darray[u8] = CanonicalJson::text(&claim.document, ArtifactObjects::field(claim, "issuer"))
                SignedClaim{
                    scheme: issuer[0:scheme_length(issuer[:])].clone(),
                    key: (get unhexed(after_scheme(issuer[:])) else return null),
                    message: without_signature(&claim.document, place),
                    signature: (get unhexed(CanonicalJson::spelled(&claim.document, place)) else return null)
                }
            return null if signed.scheme[:].sview() == "ed25519" and not Ed25519::verified(signed.key[:], signed.message[:], signed.signature[:])
            signed

        # Whether `issuer` is one of the texts in `issuers`, each ended by nought.
        def listed(issuers: view[u8], issuer: view[u8]) -> bool can[Abort.Panic]:
            for index, byte in issuers.enumerate() |start: mutable usize = 0|:
                if byte == 0:
                    return true if issuers[start:index].sview() == issuer.sview()
                    start <- index + 1
            false

    private:
        # The encoding without the member whose value is at `place`. A claim's `signature` stands between two others.
        def without_signature(document: JsonDocument&, place: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            message: mutable darray[u8] = document.bytes[0:document.nodes[place - 1].start].clone()
            message.extend(document.bytes[document.nodes[place].end + 1:])
            message

        def scheme_length(issuer: view[u8]) -> usize can[Abort.Panic]:
            while length < issuer.len and issuer[length] != 58 |length: mutable usize = 0| -> length:
                length <- length + 1

        def after_scheme(issuer: view[u8]) -> sview can[Abort.Panic]:
            colon: usize = scheme_length(issuer)
            issuer[(colon + 1 if colon < issuer.len else colon):].sview()

        # The bytes a text spells in hexadecimal digits of either case, or null.
        def unhexed(text: sview) -> darray[u8]? can[Abort.Panic, Memory.Allocate]:
            return null if text.len % 2 != 0 or (any byte in text where CanonicalJson::nibble(lowered(byte)) < 0)
            [(CanonicalJson::nibble(lowered(text[2 * index])) * 16 + CanonicalJson::nibble(lowered(text[2 * index + 1]))).u8() for index in 0..<text.len / 2]

        def lowered(byte: u8) -> u8:
            byte + 32 if byte >= 65 and byte <= 70 else byte
