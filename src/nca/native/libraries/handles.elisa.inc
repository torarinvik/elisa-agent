include "std:elisacore_dynamic_library.elisa"

module LibraryHandles:
    public:
        # The library at `path` with its symbols resolved at once and kept to itself, so that no other library is bound to them.
        def open(path: cstr) -> void&?:
            shared_library_open_handle(path) can SharedLibrary.Load

        # The entry of the library that has this name, or null where it exports none.
        def symbol(library: void&, name: cstr) -> void&?:
            shared_library_symbol_raw(library, name).cast[void&?] can Unsafe.PointerCast

        # Whether the system gave the library back.
        def close(library: void&) -> bool:
            shared_library_closed(shared_library_close_raw(library.cast[heap void&] can Unsafe.PointerCast))
