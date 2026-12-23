# Which nodes of a plan another version of an expert replaces: those that apply it and those that lead to one.
#
# A node has six numbers, as for a run of the plan: its kind, its type, its expert where it applies one, its first link and
# how many links are arguments and how many slots. A node comes after those it links to.

error RewiringError:
    Columns

module Rewiring:
    private:
        const Columns: usize = 6
        const Applies: i64 = 2

    public:
        # The places of the changed nodes up to ROOT, each after those it needs. CHANGED says it of each expert.
        def changed(nodes: view[i64], links: view[i64], root: i64, changed: view[u8]) -> darray[i64] error[RewiringError] can[Memory.Allocate, Abort.Panic]:
            raise RewiringError.Columns if nodes.len % Columns != 0 or root < 0 or root >= (nodes.len / Columns).i64()
            for place in 0..=root.usize() |places: darray[i64] = [], touched: darray[bool] = []| -> places:
                touched.push(try touches(nodes[Columns * place:Columns * (place + 1)], links, touched[:], changed))
                places.push(place.i64()) if touched[place]

    private:
        # Whether a node applies a changed expert or links to a touched node. TOUCHED has the nodes before it.
        def touches(node: view[i64], links: view[i64], touched: view[bool], changed: view[u8]) -> bool error[RewiringError] can[Abort.Panic]:
            raise RewiringError.Columns if:
                node[3] < 0 or node[4] < 0 or node[5] < 0 or node[3] + node[4] + node[5] > links.len.i64()
                node[0] == Applies and (node[2] < 0 or node[2] >= changed.len.i64())
            below: view[i64] = links[node[3]:node[3] + node[4] + node[5]]
            raise RewiringError.Columns if any link in below where link < 0 or link >= touched.len.i64()
            (node[0] == Applies and changed[node[2]] != 0) or (any link in below where touched[link])
