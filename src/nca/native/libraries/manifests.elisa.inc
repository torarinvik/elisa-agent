include "../abi/expert_abi.elisa"

# What an expert library says about itself (THEORY §93), read through the resident table so a
# library opened to read its manifest stays open for its first use under the resident limit.
module LibraryManifests:
    public:
        # Writes the checked manifest of the library at `path` as `LibraryDescriptions::written` does.
        # The caller ends the call with `ResidentLibraries::settled`.
        def written(path: cstr, output: mutable view[u8]) -> i64 error[ManifestError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires output.len > 0
            handle: void& = get (ResidentLibraries::opened(path) can Global{Read,Write}) else raise ManifestError.Unopened
            try LibraryDescriptions::written(handle, output)
