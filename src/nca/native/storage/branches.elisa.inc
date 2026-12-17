include "./directory.elisa.inc"

# A tip belongs to one planning tree. Copying it forks the branch.
# Node zero names the immutable snapshot. Every other node links back
# to an earlier tip, so a discarded sibling cannot alter its ancestors.
struct PageTip[Owner]:
    scope: u64
    node: usize

struct PageRevision[Owner]:
    parent: PageTip[Owner]
    point: PageLookup
    start: usize
    end: usize

struct PageTree[Owner]:
    scope: u64
    path: cstr
    base: PageSnapshot
    revisions: mutable darray[PageRevision[Owner]]
    payload: mutable darray[u8]
    directory_bytes: usize
    private_bytes: usize
    revision_limit: usize

struct RetainedBranches[Owner]:
    tree: PageTree[Owner]
    tips: darray[PageTip[Owner]]

struct BranchRead:
    present: bool
    bytes: darray[u8]

module PageBranches:
    public:
        # Raw page stores only. Channel zero belongs to managed catalogs.
        def open_tree[Owner](path: cstr, scope: u64, directory_bytes: usize, private_bytes: usize, revision_limit: usize) -> PageTree[Owner] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if scope == 0
            base: PageSnapshot = try IndexedPages::snapshot(path, directory_bytes)
            raise RootError.Conflict if base.firsts.count != 0 and base.firsts[0].channel == 0
            PageTree[Owner]{scope: scope, path: path, base: base, revisions: [], payload: [], directory_bytes: directory_bytes, private_bytes: private_bytes, revision_limit: revision_limit}

        def tip[Owner](tree: PageTree[Owner]&) -> PageTip[Owner]:
            PageTip[Owner]{scope: tree.scope, node: tree.revisions.count}

        # Both limits include abandoned and superseded writes until the
        # tree is compacted or released. No file authority is needed to speculate.
        def write[Owner](tree: mutable PageTree[Owner]&, parent: PageTip[Owner], point: PageLookup, bytes: view[u8]) -> void error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Conflict if parent.scope != tree.scope or parent.node > tree.revisions.count or point.channel == 0
            raise RootError.Exhausted if tree.revisions.count >= tree.revision_limit
            raise RootError.Exhausted if tree.payload.count > tree.private_bytes or bytes.len > tree.private_bytes - tree.payload.count
            tree.revisions <- tree.revisions.push(PageRevision[Owner]{parent: parent, point: point, start: tree.payload.count, end: tree.payload.count + bytes.len})
            tree.payload <- tree.payload.extend(bytes)

        # At a quiescent boundary supply every live tip, including pins and
        # continuations. Return replacement tips in caller order. The new
        # scope prevents an old node number from aliasing a retained edit.
        def retain[Owner](tree: PageTree[Owner], roots: view[PageTip[Owner]], scope: u64) -> RetainedBranches[Owner] error[RootError] can[Abort.Panic, Memory.Allocate, Memory.Release]:
            try retain_as[Owner, Owner](tree, roots, scope)

        # Distinct generations prevent pre-compaction tips from naming
        # renumbered nodes. Repeated sites still need the scope check.
        def retain_as[Owner, Next](tree: PageTree[Owner], roots: view[PageTip[Owner]], scope: u64) -> RetainedBranches[Next] error[RootError] can[Abort.Panic, Memory.Allocate, Memory.Release]:
            raise RootError.Conflict if scope <= tree.scope
            mapping: mutable darray[usize] =
                for root in roots |marked: mutable darray[usize] = [0 for _ in 0..<(tree.revisions.count + 1)]| -> marked:
                    raise RootError.Conflict if root.scope != tree.scope or root.node > tree.revisions.count
                    while node != 0 and marked[node] == 0 |node: mutable usize = root.node, marked|:
                        marked[node] <- 1
                        node <-
                            parent: PageTip[Owner] = tree.revisions[node - 1].parent
                            raise RootError.Corrupt if parent.scope != tree.scope or parent.node >= node
                            parent.node
            revisions, payload = |mapping|
                for index, item in tree.revisions.enumerate() |revisions: mutable darray[PageRevision[Next]] = [], payload: mutable darray[u8] = [], mapping| -> (revisions, payload):
                    if mapping[index + 1] != 0:
                        revisions <-
                            parent: PageTip[Next] = PageTip[Next]{scope: scope, node: mapping[item.parent.node]}
                            revisions.push(PageRevision[Next]{parent: parent, point: item.point, start: payload.count, end: payload.count + (item.end - item.start)})
                        payload <- payload.extend(tree.payload[item.start:item.end])
                        mapping[index + 1] <- revisions.count
            compacted: PageTree[Next] = PageTree[Next]{
                scope: scope, path: tree.path, base: tree.base, revisions: revisions, payload: payload,
                directory_bytes: tree.directory_bytes, private_bytes: tree.private_bytes, revision_limit: tree.revision_limit
            }
            RetainedBranches[Next]{tree: compacted, tips: [PageTip[Next]{scope: scope, node: mapping[root.node]} for root in roots]}

        def read[Owner](tree: PageTree[Owner]&, branch: PageTip[Owner], point: PageLookup, budget: usize) -> BranchRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            if (try revision(tree, branch, point)) is item:
                raise RootError.Exhausted if item.end - item.start > budget
                return BranchRead{present: true, bytes: darray[u8](tree.payload[item.start:item.end])}
            if (try IndexedPages::lookup(tree.path, &tree.base, point.channel, point.address)) is extent:
                if extent.address == point.address:
                    return BranchRead{present: true, bytes: try IndexedPages::fetched(tree.path, extent, budget)}
            BranchRead{present: false, bytes: []}

        # The caller selects changed keys in strict key order. Only the
        # newest reachable value for each key enters the atomic checkpoint.
        def publish[Owner](tree: PageTree[Owner]&, branch: PageTip[Owner], selected: view[PageLookup], transaction: u64, clock: u64) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if selected.len == 0 or transaction == 0 or transaction == tree.base.root.transaction
            raise RootError.Exhausted if tree.directory_bytes < 16 or selected.len > (tree.directory_bytes - 16) / 40
            changes: darray[PageChange] =
                for index, point in selected.enumerate() |changes: mutable darray[PageChange] = []| -> changes:
                    if index > 0:
                        previous: PageLookup = selected[index - 1]
                        raise RootError.Conflict if previous.channel > point.channel or (previous.channel == point.channel and previous.address >= point.address)
                    changes <-
                        item: PageRevision[Owner] = get (try revision(tree, branch, point)) else raise RootError.Conflict
                        changes.push(PageChange{channel: point.channel, address: point.address, bytes: tree.payload[item.start:item.end]})
            try IndexedPages::advance(tree.path, &tree.base, transaction, clock, &changes, tree.directory_bytes)

    private:
        def revision[Owner](tree: PageTree[Owner]&, branch: PageTip[Owner], point: PageLookup) -> PageRevision[Owner]? error[RootError] can[Abort.Panic]:
            raise RootError.Conflict if branch.scope != tree.scope or branch.node > tree.revisions.count or point.channel == 0
            while node != 0 |node: mutable usize = branch.node|:
                item: PageRevision[Owner] = tree.revisions[node - 1]
                return item if item.point.channel == point.channel and item.point.address == point.address
                raise RootError.Corrupt if item.parent.scope != tree.scope or item.parent.node >= node
                node <- item.parent.node
            null
