include "../abi/expert_abi.elisa"

# What an expert library says about itself (THEORY §93), read through the resident table so a
# library opened to read its manifest stays open for its first use under the resident limit.
module LibraryManifests:
    public:
        # Writes the manifest of the library at `path` at the start of `output` and returns its
        # length once it is checked: well formed, and every entry it names exported (§93.3). A
        # length larger than `output.len` asks for that much room, and nothing is checked then.
        # The caller ends the call with `ResidentLibraries::settled`.
        def written(path: cstr, output: mutable view[u8]) -> i64 error[ManifestError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires output.len > 0
            handle: void& = get (ResidentLibraries::opened(path) can Global{Read,Write}) else raise ManifestError.Unopened
            length: i64 = |output|
                describe: void& = get lookup_symbol(handle, "nca_manifest_v1") else raise ManifestError.Undescribed
                describe.call_as[fn(mutable u8&, usize) -> i64](&output[0], output.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            raise ManifestError.Undescribed if length <= 0
            return length if length > output.len.i64()
            try accepted(handle, try Manifests::read(output[0:length.usize()]), length)

    private:
        # `length`, once `manifest` is well formed and the library exports every entry it names.
        def accepted(handle: void&, manifest: ExpertManifest, length: i64) -> i64 error[ManifestError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            try Manifests::checked(manifest)
            raise ManifestError.MissingEntry if any entry in manifest.entries where not exported(handle, entry)
            length

        # Whether the library exports the entry `name`.
        def exported(handle: void&, name: sview) -> bool can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            terminated: darray[u8] = [(name[position] if position < name.len else 0) for position in 0..<name.len + 1]
            lookup_symbol(handle, (&terminated[0]).cast[cstr]) is not null
