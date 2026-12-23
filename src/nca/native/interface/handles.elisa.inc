"""
What the library keeps for a host between calls lives at an address of its own, which the host holds as a number and
gives back to have it let go.
"""
extern calloc(count: usize, size: usize) -> uintptr
extern free(pointer: heap void&) -> void

module Handles:
    public:
        # What a handle stands for. Pass it whole to a function: memory that is taken through one of its fields here would
        # be the caller's.
        def at[T](handle: uintptr) -> mutable T& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable T&] can Unsafe.PointerCast

        def settled[T](value: T, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            requires handle.len == 1
            handle[0] <-
                address = calloc(1, size_of(T))
                assert address != 0
                _ =
                    place: mutable T& = at[T](address)
                    place[0] <- move value
                address
            0

        def closed[T](handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable T& = at[T](handle)
                dropped[T](move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

    private:
        def dropped[T](value: T) -> void can[Memory.Release]:
            destroy value
