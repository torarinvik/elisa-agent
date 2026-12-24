"""Which blocks of a library are worth trying for a key (THEORY §66.4)."""
include "./shelves.elisa.inc"
include "./key_columns.elisa.inc"

module Shortlists:
    public:
        # The numbers of the `near` names nearest a key that have a block, and then of the `read` blocks that the most experts
        # read, each once.
        def tried(shelf: Shelf&, columns: KeyColumns&, key: view[f32], near: usize, read: usize) -> darray[i64] error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            offered: darray[i64] = [...[Shelves::number(shelf, name_at(columns, place)) for place in try KeyFiles::nearest(columns, key, near)], ...Shelves::most_read(shelf, read)]
            for number in offered |numbers: mutable darray[i64] = []| -> numbers:
                numbers.push(number) if number >= 0 and not (any known in numbers where known == number)

    private:
        def name_at[@storage](columns: KeyColumns& @storage, place: usize) -> view[u8] @storage can[Abort.Panic]:
            columns.texts[(columns.ends[place - 1] if place > 0 else 0):columns.ends[place]]
