"""What is claimed about experts in a `PackageStore`."""
include "./evaluations.elisa.inc"
include "../public/packages/package_stores.elisa"

module StoredClaims:
    public:
        # Everything that is claimed about the object an identity names, which borrows from the store.
        def about[@storage](store: PackageStore& @storage, identity: sview) -> darray[ArtifactObject] @storage can[Abort.Panic, Memory.Allocate]:
            subject: usize = get PackageStores::find(store, AttestedClaims::subject(identity)) else return []
            [(try ArtifactStore::decoded(PackageStores::encoding(store, claim)) else panic("a store holds only objects that can be read")) for claim in PackageStores::claims(store, subject)]
