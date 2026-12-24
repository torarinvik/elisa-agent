"""
What trusted issuers attest of an expert in a package's folder of objects, `store` in the package. `issuers` are texts that
each end with nought. With `signed` 1 they are keys, `ed25519:` and 64 hexadecimal digits, and only what these signed is
believed. With 0 they are names, which nothing authenticates.

`evidence_outcomes` gives whether the expert `identity` was right on each sample of a benchmark, 1 or 0 in `outcomes`, as
the evidence calls take them. If nobody believed evaluated it there, the call answers 174, and where they disagree 175.
`evidence_attested` gives in `held` whether the expert is attested never to fail, and whether an output of it was refuted.

`evidence_vote_risk` bounds how often a majority over routes is wrong or abstains, given each route's risk: as if they
failed independently of each other, or with `independent` 0 however they depend. The bound is the least double not below
the exact one. A risk that is not between 0 and 1 answers 23.
"""
include "../../evidence/evaluations.elisa.inc"
include "../../evidence/voting.elisa.inc"

module EvaluationsInterface:
    private:
        const Shape: i32 = 20
        const Setting: i32 = 23
        const Small: i32 = 162

        const Disagreement: i32 = 175
        const Folder: i32 = 176

        def texts(issuers: view[u8]) -> bool can[Abort.Panic]:
            issuers.len == 0 or issuers[issuers.len - 1] == 0

        # The texts in `issuers`, each of which ends with nought.
        def split[@owner](issuers: view[u8]) -> darray[sview] @owner can[Abort.Panic, Memory.Allocate]:
            _, found =
                for place, byte in issuers.enumerate() |start: usize = 0, found: mutable darray[sview] = []| -> (start, found):
                    if byte == 0:
                        found.push(issuers[start:place].sview())
                        start <- place + 1
            found

        def trusted_of(issuers: view[sview], signed: u32) -> TrustedIssuers:
            TrustedIssuers.Signed(issuers) if signed != 0 else TrustedIssuers.Named(issuers)

        def given(found: darray[bool]?, outcomes: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic]:
            bits: darray[bool] = get found else return 174
            size[0] <- bits.count.u64()
            return Small if outcomes.len < bits.count
            outcomes[0:bits.len] <- [1 if bit else 0 for bit in bits]
            0

        def path(folder: cstr) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            ended: mutable darray[u8] = folder[0:folder.len].clone()
            ended <- ended.push(0)
            ended

    public:
        def vote_risk(risks: view[f64], independent: u32, bound: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if bound.len != 1
            return Setting if not VoteRisks::fit(risks)
            bound[0] <- VoteRisks::independent(risks) if independent != 0 else VoteRisks::dependent(risks)
            0

        def outcomes(folder: cstr, identity: view[u8], benchmark: view[u8], issuers: view[u8], signed: u32, outcomes: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if size.len != 1 or not texts(issuers)
            stored: StoredObjects = try ArtifactStore::read(path(folder)[:]) else return Folder
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored) else return Folder
            can OtherSchemes with NoOtherSchemes():
                catch AttestedClaims::outcomes(objects[:], identity.sview(), benchmark.sview(), trusted_of(split(issuers)[:], signed)):
                    found: return given(found, outcomes, size)
                    error _: return Disagreement

        def attested(folder: cstr, identity: view[u8], issuers: view[u8], signed: u32, held: mutable view[u32]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if held.len != 2 or not texts(issuers)
            stored: StoredObjects = try ArtifactStore::read(path(folder)[:]) else return Folder
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored) else return Folder
            names: darray[sview] = split(issuers)
            can OtherSchemes with NoOtherSchemes():
                held[0] <- 1 if AttestedClaims::exact(objects[:], identity.sview(), trusted_of(names[:], signed)) else 0
                held[1] <- 1 if AttestedClaims::refuted(objects[:], identity.sview(), trusted_of(names[:], signed)) else 0
                return 0

export fn elisa_agent_evidence_outcomes(folder: cstr, identity: view[u8], benchmark: view[u8], issuers: view[u8], signed: u32, outcomes: mutable view[u8], size: mutable view[u64]) -> i32 = EvaluationsInterface::outcomes
export fn elisa_agent_evidence_attested(folder: cstr, identity: view[u8], issuers: view[u8], signed: u32, held: mutable view[u32]) -> i32 = EvaluationsInterface::attested
export fn elisa_agent_evidence_vote_risk(risks: view[f64], independent: u32, bound: mutable view[f64]) -> i32 = EvaluationsInterface::vote_risk
