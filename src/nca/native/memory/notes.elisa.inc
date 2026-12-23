"""
The scratchpad (THEORY §76.6): notes over a count of steps, each under a name and held until it is written again,
dropped, or as old as the life it was given. A note has a number, and its writer keeps what it says under it.
"""
include "./keys.elisa.inc"

struct NoteTimes:
    written: i64
    # The first step that no longer holds the note, or -1.
    ends: i64

struct NoteTable:
    # The most notes held at once, or -1 for any number.
    capacity: i64
    step: mutable i64
    names: mutable KeyTable
    times: mutable darray[NoteTimes]
    # No note ends before this step.
    soonest: mutable i64

module Notes:
    public:
        const Full: i64 = -1

        def empty(capacity: i64) -> NoteTable can[Memory.Allocate]:
            NoteTable{capacity: capacity, step: 0, names: KeyTables::empty(), times: [], soonest: Never}

        # The number of the note under a name, or -1.
        def number(notes: NoteTable&, name: view[u8]) -> i64 can[Abort.Panic]:
            KeyTables::number(&notes.names, 0, name)

        # Leave a note for LIFE steps, or with -1 for good, in place of the one before it. Gives its number, or `Full`.
        def written(notes: mutable NoteTable&, name: view[u8], life: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires life == -1 or life >= 1
            row: i64 = |notes|
                known: i64 = number(notes, name)
                return Full if known < 0 and notes.capacity >= 0 and notes.names.count.i64() >= notes.capacity
                known if known >= 0 else KeyTables::added(&notes.names, 0, name)
            notes.soonest <- |notes|
                times: NoteTimes = NoteTimes{written: notes.step, ends: -1 if life < 0 else notes.step + life if life <= Never - notes.step else Never}
                if row == notes.times.count.i64():
                    notes.times.push(times)
                else:
                    notes.times[row] <- times
                times.ends if times.ends >= 0 and times.ends < notes.soonest else notes.soonest
            row

        def age(notes: NoteTable&, row: i64) -> i64 can[Abort.Panic]:
            requires row >= 0 and row < notes.times.count
            notes.step - notes.times[row].written

        def dropped(notes: mutable NoteTable&, row: i64) -> void can[Memory.Allocate, Abort.Panic]:
            KeyTables::removed(&notes.names, row)

        # The numbers of the notes that are as old as their lives at a step.
        def ending(notes: NoteTable&, step: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if step < notes.soonest
            [row.i64() for row, times in notes.times.enumerate() if notes.names.rows[row].held and times.ends >= 0 and times.ends <= step]

        # Go to a step, at which the notes at ENDED are dropped.
        def advanced(notes: mutable NoteTable&, step: i64, ended: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            notes.step <- step
            return if step < notes.soonest
            for row in ended |notes|:
                KeyTables::removed(&notes.names, row)
            notes.soonest <- (times.ends if notes.names.rows[row].held and times.ends >= 0 and times.ends < soonest else soonest for row, times in notes.times.enumerate() with soonest: i64 = Never)

    private:
        const Never: i64 = 0x7fffffffffffffff
