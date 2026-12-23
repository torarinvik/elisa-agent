# The expert libraries in a folder, found and described without a host language (§93.4).
include "std:elisacore_directories.elisa"
include "std:collections.elisa"

# The libraries found in a folder, in the byte order of their paths, each with the checked
# manifest it exports or the reason it was refused.
struct Discovery:
    # The NUL-terminated path of each library one after another, and where each ends.
    paths: darray[u8]
    path_ends: darray[i64]
    # The manifest encoding of each library one after another, and where each ends; a refused
    # library adds no bytes.
    manifests: darray[u8]
    manifest_ends: darray[i64]
    # The `ManifestError` code each library was refused with, or nought where it was accepted.
    refusals: darray[i64]

module ExpertRegistry:
    public:
        # Every library in `folder` whose name ends in `.so` or `.dylib`, read and checked in the
        # byte order of their names, so of two that claim one reference the later is refused. No
        # library stays open past the resident limit once its manifest is read.
        def discovered(folder: cstr) -> Discovery error[ManifestError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            paths, path_ends = try libraries(folder)
            manifests, manifest_ends, refusals = described(&paths, &path_ends) can Global{Read,Write}
            Discovery{paths: paths, path_ends: path_ends, manifests: manifests, manifest_ends: manifest_ends, refusals: refusals}

        # The path of every such library in that order, each with a zero byte behind it, and where each ends.
        def libraries(folder: cstr) -> (paths: darray[u8], ends: darray[i64]) error[ManifestError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            _, found, found_ends =
                directory: Directory = try opened(folder)
                found, found_ends = libraries_in(&directory, folder[:])
                (Directories::close(directory), found, found_ends)
            in_name_order(&found, &found_ends)

        # The checked manifest of the library at `path`.
        def manifest(path: cstr) -> darray[u8] error[ManifestError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try (manifest_in(path, Room, true) can Global{Read,Write})

    private:
        # Room for a manifest before a library is asked again with as much as it needs.
        const Room: usize = 4096

        def opened(folder: cstr) -> Directory error[ManifestError] can[Blocking.IO, Memory.Allocate]:
            catch (Directories::open(folder)):
                directory:
                    directory
                error failure:
                    raise ManifestError.UnreadableFolder

        def ends_with(name: sview, suffix: sview) -> bool can[Abort.Panic]:
            name.len > suffix.len and name[name.len - suffix.len:] == suffix

        # The NUL-terminated paths of the libraries left in `directory`, and where each ends.
        def libraries_in(directory: Directory&, folder: sview) -> (paths: darray[u8], ends: darray[i64]) can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            while true |paths: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (paths, ends):
                name: sview = get Directories::next(directory) else break
                if ends_with(name, ".so") or ends_with(name, ".dylib"):
                    paths.extend([(folder[position] if position < folder.len else 47 if position == folder.len else name[position - folder.len - 1] if position <= folder.len + name.len else 0) for position in 0..<folder.len + name.len + 2])
                    ends <- ends.push(paths.count.i64())

        # Sort borrowed path spans while the original packing stays alive.
        def in_name_order(paths: darray[u8]&, ends: darray[i64]&) -> (paths: darray[u8], ends: darray[i64]) can[Abort.Panic, Memory.Allocate]:
            order: mutable darray[view[u8]] = [paths[start_of(ends, index):end.usize()] for index, end in ends.enumerate()]
            sort[view[u8]](order, before)
            for path in order |sorted: mutable darray[u8] = [], sorted_ends: mutable darray[i64] = []| -> (sorted, sorted_ends):
                sorted.extend(path)
                sorted_ends.push(sorted.count.i64())

        def start_of(ends: darray[i64]&, index: usize) -> usize can[Abort.Panic]:
            (0 if index == 0 else ends[index - 1]).usize()

        def before(left: view[u8], right: view[u8]) -> bool:
            for index, byte in left.enumerate() |result: mutable bool = left.len < right.len| -> result:
                break if index >= right.len
                if byte != right[index]:
                    result <- byte < right[index]
                    break

        # Each library's manifest, or the code of the reason it was refused.
        def described(paths: darray[u8]&, ends: darray[i64]&) -> (manifests: darray[u8], ends: darray[i64], refusals: darray[i64]) can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for index in 0..<ends.count |manifests: mutable darray[u8] = [], manifest_ends: mutable darray[i64] = [], refusals: mutable darray[i64] = []| -> (manifests, manifest_ends, refusals):
                outcome: (manifest: darray[u8], refusal: i64) =
                    path: cstr = (&paths[start_of(ends, index)]).cast[cstr]
                    catch (accepted(path, &manifests, &manifest_ends) can Global{Read,Write}):
                        manifest:
                            (manifest, 0)
                        error failure:
                            empty: darray[u8] = []
                            (empty, failure.i64() + 1)
                _ = ResidentLibraries::settled() can Global{Read,Write}
                manifests.extend(outcome.manifest[:])
                manifest_ends <- manifest_ends.push(manifests.count.i64())
                refusals <- refusals.push(outcome.refusal)

        # The manifest of the library at `path`, refused if a library before it claims its reference.
        def accepted(path: cstr, manifests: darray[u8]&, ends: darray[i64]&) -> darray[u8] error[ManifestError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            manifest: darray[u8] = try (manifest_in(path, Room, true) can Global{Read,Write})
            raise ManifestError.Duplicate if (try claimed(&manifest, manifests, ends))
            manifest

        # Whether a manifest among `manifests` claims the reference of `manifest`.
        def claimed(manifest: darray[u8]&, manifests: darray[u8]&, ends: darray[i64]&) -> bool error[ManifestError] can[Abort.Panic, Memory.Allocate]:
            length: i64 = try Manifests::reference_length(manifest[0:manifest.count])
            any index in 0..<ends.count where claims(manifests, ends, index, manifest[0:length.usize()])

        # Whether the manifest at `index` among `manifests` starts with `reference`.
        def claims(manifests: darray[u8]&, ends: darray[i64]&, index: usize, reference: view[u8]) -> bool can[Abort.Panic]:
            start: usize = (0 if index == 0 else ends[index - 1]).usize()
            ends[index].usize() - start >= reference.len and (all position in 0..<reference.len where manifests[start + position] == reference[position])

        # The manifest of the library at `path`, asked with `room` bytes and, if it needs more,
        # once `again` with as many as it asked for.
        def manifest_in(path: cstr, room: usize, again: bool) -> darray[u8] error[ManifestError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            written: (bytes: darray[u8], length: i64) =
                bytes: mutable darray[u8] = [0 for _ in 0..<room]
                raise ManifestError.Undescribed if bytes.count == 0
                length: i64 = try (LibraryManifests::written(path, bytes[0:bytes.count]) can Global{Read,Write})
                (bytes, length)
            return [written.bytes[position] for position in 0..<written.length.usize()] if written.length <= room.i64()
            raise ManifestError.Undescribed if not again
            try (manifest_in(path, written.length.usize(), false) can Global{Read,Write})
