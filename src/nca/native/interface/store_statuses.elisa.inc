include "../storage/roots.elisa.inc"

# The statuses of a store's refusals, which the calls on stores, memories and records share.
module StoreStatuses:
    public:
        def of(reason: RootError) -> i32:
            match reason:
                RootError.Corrupt: 1
                RootError.Unsupported: 2
                RootError.Conflict: 3
                RootError.Storage: 4
                RootError.Uncertain: 5
                RootError.Exhausted: 6
                RootError.Capacity: 7
                RootError.RetainedParent: 8
                RootError.MissingParent: 9
                RootError.DigestMismatch: 10
                RootError.SupersessionType: 11
                RootError.Refused: 160
                RootError.Unreadable: 248
                RootError.EarlierFormat: 249
                RootError.NeedsCursor: 250
