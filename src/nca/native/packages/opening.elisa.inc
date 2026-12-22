# Whether an expert library is the expert an object describes.
include "../libraries/descriptions.elisa.inc"
include "./store.elisa.inc"

module ExpertLibraries:
    public:
        # `path`, ended by nought, once the library there turns out to describe the expert as its object does. That runs
        # the library's initialisers. It is closed again, and nothing of it is kept.
        def confirmed(path: darray[u8], expert: ArtifactObject&) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires path.count > 0 and path[path.count - 1] == 0
            handle: void& = get open_library((&path[0]).cast[cstr], NowAndLocal) else raise PackageError.Library
            defer block:
                _ = close_library(handle)
            raise PackageError.Manifest if not (try described_by(handle, expert))
            path

    private:
        # RTLD_NOW alone: symbols resolve at once and, unless the platform says otherwise, stay the library's own.
        const NowAndLocal: i32 = 2
        # Room for a manifest before a library is asked again with as much as it needs.
        const Room: usize = 4096

        def described_by(handle: void&, expert: ArtifactObject&) -> bool error[PackageError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            encoded: darray[u8] = try manifest_of(handle, Room, true)
            ArtifactObjects::agrees(expert, try decoded(encoded[:]))

        # The manifest, asked for with `room` bytes and, if it needs more, once `again` with as many as it asked for.
        def manifest_of(handle: void&, room: usize, again: bool) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            written: (bytes: darray[u8], length: usize) =
                output: mutable darray[u8] = [0 for _ in 0..<room]
                length: usize = try described(handle, output[:])
                (output, length)
            return written.bytes[0:written.length].clone() if written.length <= room
            raise PackageError.Library if not again
            try manifest_of(handle, written.length, false)

        def described(handle: void&, output: mutable view[u8]) -> usize error[PackageError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            catch LibraryDescriptions::written(handle, output):
                length:
                    length.usize()
                error reason:
                    raise PackageError.Library

        def decoded(encoded: view[u8]) -> ExpertManifest error[PackageError] can[Abort.Panic, Memory.Allocate]:
            catch Manifests::read(encoded):
                manifest:
                    manifest
                error reason:
                    raise PackageError.Library
