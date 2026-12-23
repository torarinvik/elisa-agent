"""A Python caller's episodes: pairs of an action and an outcome, by the numbers that dictionaries give their labels."""
include "./python_pairs.elisa.inc"

# Writes the numbers of the next pairs of an iterator, an action and its outcome or -1 for a missing one, and answers how many
# pairs there were, or -1 for a label without a number and for what is no pair.
def pack_episode(episode: py::Object, tuple_type: py::Object, unpack: py::Object, actions: py::Object, outcomes: py::Object, missing: py::Object, rows: mutable view[i64]) -> i64 can[Abort.Panic]:
    return -1 if rows.len % 2 != 0 or PyIter_Check(episode) == 0
    for index in 0..<(rows.len / 2) |rows|:
        pair: py::Object =
            item: py::Object = get PyIter_Next(episode) else return index.i64()
            get take_pair(item, tuple_type, unpack) else return -1
        defer block:
            Py_DecRef(pair)
        return -1 if PyTuple_Size(pair) != 2
        action: py::Object = get PyTuple_GetItem(pair, 0) else return -1
        outcome: py::Object = get PyTuple_GetItem(pair, 1) else return -1
        rows[2 * index] <- label_code(actions, action)
        return -1 if rows[2 * index] < 0
        rows[2 * index + 1] <-
            if outcome == missing:
                -1
            else:
                code = label_code(outcomes, outcome)
                return -1 if code < 0
                code
    (rows.len / 2).i64()
