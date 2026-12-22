"""
Whose turn it is with the process's open expert libraries. `ResidentLibraries` keeps one table for the
process and has no lock of its own, so threads that call C take turns with it.
"""
include "std:elisacore_runtime_prelude.elisa"
include "std:elisacore_runtime_atomics.elisa"

@link_name("usleep")
extern pause_microseconds(duration: u32) -> i32

module LibraryTurns:
    private:
        global mutable library_turn: AtomicCell[i32] = zeroed
        # How long a thread sleeps before it asks again.
        const Pause: u32 = 50

    public:
        # Wait for the turn. A thread that has it must not ask for it again.
        def begun() -> void can[Global.Read, Global.Write]:
            can Global{Read,Write}, Atomics.Exchange:
                while atomic_exchange_acqrel(&library_turn, 1) != 0:
                    _ = pause_microseconds(Pause)

        def ended() -> void can[Global.Read, Global.Write]:
            can Global{Read,Write}, Atomics.Store:
                atomic_store_release(&library_turn, 0)
