"""
What the claims in a Python caller's store say of experts, and whom of their issuers the caller believes.

The issuers are names alone, or with `signed` keys that are believed for what they signed. `verified` says of a scheme, a key, a
message and a signature whether they belong together, and is asked only about other schemes than `ed25519`.
"""
include "../credit/calls.elisa.inc"
include "../packages/python_objects.elisa.inc"
include "./stored_claims.elisa.inc"

extern PyBytes_FromStringAndSize(bytes: u8&, size: isize) -> py::Object?

# Whether anybody believed evaluated an expert on a benchmark, and a byte for each sample, 1 where it was right.
struct ClaimedOutcomes:
    evaluated: bool
    right: darray[u8]

module PythonClaims:
    private:
        def bytes_of(bytes: view[u8]) -> py::Object error[NumberingError] can[Abort.Panic]:
            nothing: u8 = 0
            get PyBytes_FromStringAndSize(&bytes[0] if bytes.len > 0 else &nothing, bytes.len.isize()) else raise NumberingError.Raised

        def asked(verified: py::Object, claim: SignedClaim&) -> bool error[NumberingError] can[Abort.Panic]:
            scheme: py::Object = try bytes_of(claim.scheme[:])
            defer block:
                Py_DecRef(scheme)
            key: py::Object = try bytes_of(claim.key[:])
            defer block:
                Py_DecRef(key)
            message: py::Object = try bytes_of(claim.message[:])
            defer block:
                Py_DecRef(message)
            signature: py::Object = try bytes_of(claim.signature[:])
            defer block:
                Py_DecRef(signature)
            told: py::Object = try PythonCalls::applied(verified, [scheme, key, message, signature][:])
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # Where the caller's function raised, nothing more is asked and nothing is believed.
        handler static AskedSchemes(verified: py::Object) for OtherSchemes:
            def verified(claim: SignedClaim&) -> bool:
                return false if PyErr_Occurred() != null
                try asked(verified, claim) else false

        def trusted_of(issuers: view[sview], signed: bool) -> TrustedIssuers:
            TrustedIssuers.Signed(issuers) if signed else TrustedIssuers.Named(issuers)

        # An answer, unless the caller's function raised on the way to it.
        def heard(answer: bool) -> bool error[NumberingError]:
            raise NumberingError.Raised if PyErr_Occurred() != null
            answer

    public:
        def outcomes(store: ObjectStore&, identity: sview, benchmark: sview, issuers: darray[sview], signed: bool, verified: py::Object) -> ClaimedOutcomes error[AttestationError, NumberingError] can[Abort.Panic, Memory.Allocate]:
            can OtherSchemes with AskedSchemes(verified):
                right: darray[bool] =
                    found: darray[bool]? = try AttestedClaims::outcomes(StoredClaims::about(&store.kept, identity)[:], identity, benchmark, trusted_of(issuers[:], signed))
                    raise NumberingError.Raised if PyErr_Occurred() != null
                    get found else return ClaimedOutcomes{evaluated: false, right: []}
                return ClaimedOutcomes{evaluated: true, right: [(1 if one else 0) for one in right]}

        # Whether somebody believed attests that an expert never fails.
        def exact(store: ObjectStore&, identity: sview, issuers: darray[sview], signed: bool, verified: py::Object) -> bool error[NumberingError] can[Abort.Panic, Memory.Allocate]:
            can OtherSchemes with AskedSchemes(verified):
                return try heard(AttestedClaims::exact(StoredClaims::about(&store.kept, identity)[:], identity, trusted_of(issuers[:], signed)))

        # Whether somebody believed found an output of an expert that another run did not give.
        def refuted(store: ObjectStore&, identity: sview, issuers: darray[sview], signed: bool, verified: py::Object) -> bool error[NumberingError] can[Abort.Panic, Memory.Allocate]:
            can OtherSchemes with AskedSchemes(verified):
                return try heard(AttestedClaims::refuted(StoredClaims::about(&store.kept, identity)[:], identity, trusted_of(issuers[:], signed)))
