"""The bytes of a learner in a file, for the programs beside this one."""
include "std:posix_file.elisa"

module KeptBytes:
    public:
        def written(path: cstr, bytes: view[u8]) -> bool can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path, "wb") else return false
            whole: bool = fwrite((&bytes[0]).cast[void&], 1, bytes.len, stream) == bytes.len
            fclose(stream) == 0 and whole

        def read(path: cstr) -> darray[u8]? can[Blocking.IO, Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path, "rb") else return null
            defer block:
                _ = fclose(stream)
            buffer: mutable u8[4096] = []
            while true |bytes: mutable darray[u8] = [], buffer| -> bytes:
                count: usize = fread((&buffer[0]).cast[mutable void&], 1, 4096, stream)
                bytes.extend(buffer[0:count])
                break if count == 0
