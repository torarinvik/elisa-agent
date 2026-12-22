include "../abi/manifest.elisa"

# Opening an expert library and checking what it says about itself, whoever keeps it open.
@link_name("dlopen")
extern open_library(path: cstr, mode: i32) -> void&?
@link_name("dlsym")
extern lookup_symbol(library: void&, name: cstr) -> void&?
@link_name("dlclose")
extern close_library(library: void&) -> i32

module LibraryDescriptions:
    public:
        # Writes the manifest of the open library `handle` at the start of `output` and returns its
        # length once it is checked: well formed, and every entry it names exported (§93.3). A
        # length larger than `output.len` asks for that much room, and nothing is checked then.
        def written(handle: void&, output: mutable view[u8]) -> i64 error[ManifestError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires output.len > 0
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
