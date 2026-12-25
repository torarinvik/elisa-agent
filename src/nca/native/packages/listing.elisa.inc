# The packages an `agent.lock` lists (`nca.agents.Lock`): JSON in any spelling, since nothing names it by a digest.
include "std:elisacore_json.elisa"
include "std:utf8.elisa"
include "./files.elisa.inc"

# Each package's name, distribution, version and reference one after another, and where each ends. A distribution or a
# version that is not known is empty.
struct PackageListing:
    texts: darray[u8]
    ends: darray[i64]

module PackageListings:
    public:
        const Columns: usize = 4

        # The listing in the file at the nought-terminated `path`.
        def read(path: view[u8]) -> PackageListing error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            requires path.len > 0
            bytes: darray[u8] = try DigestFiles::contents(path)
            raise PackageError.Listing if not Utf8::valid(bytes[:])
            try (parsed(bytes[:].sview()) can Global{Read,Write})

        def count(listing: PackageListing&) -> usize:
            listing.ends.count / Columns

        def text[@r](listing: PackageListing& @r, package: usize, column: usize) -> view[u8] @r can[Abort.Panic]:
            index: usize = package * Columns + column
            listing.texts[(0 if index == 0 else listing.ends[index - 1]).usize():listing.ends[index].usize()]

        def reference(listing: PackageListing&, package: usize) -> sview can[Abort.Panic]:
            text(listing, package, 3).sview()

        # The packages of a lock whose document is read already.
        def listed[@r](lock: JsonValueHandle[r]) -> PackageListing error[JsonAccessError] can[Abort.Panic, Memory.Allocate]:
            raise JsonAccessError.WrongType if not unrepeated(lock) or (try json_handle_as_number(try json_handle_get(lock, "elisa-agent-lock"))) != Version
            packages: JsonValueHandle[r] = try json_handle_get(lock, "packages")
            raise JsonAccessError.WrongType if not json_handle_is_array(packages)
            for index in 0..<json_handle_array_len(packages) |texts: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> PackageListing{texts: texts, ends: ends}:
                package: JsonValueHandle[r] = try json_handle_at(packages, index)
                raise JsonAccessError.WrongType if not unrepeated(package)
                columns: darray[sview] = ["name", "distribution", "version", "ref"]
                for column in columns |texts, ends|:
                    texts.extend(try column_of(package, column))
                    ends.push(texts.count.i64())

    private:
        const Version: f64 = 1.0

        # The document is read in the region of the result, which copies out of it.
        def parsed[@r](text: sview) -> PackageListing @r error[PackageError] can[Abort.Panic, Memory.Allocate, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](text) can Global{Read,Write}
            raise PackageError.Listing if document.code != JsonErrorCode.OK
            catch listed(json_handle_from_result(document)):
                listing:
                    listing
                error reason:
                    raise PackageError.Listing

        # A text of a package. Only a distribution and a version may be null.
        def column_of[@r](package: JsonValueHandle[r], column: sview) -> sview @r error[JsonAccessError]:
            value: JsonValueHandle[r] = try json_handle_get(package, column)
            return "" if json_handle_is_null(value) and (column == "distribution" or column == "version")
            try json_handle_as_string(value)

        # Whether `value` is an object that gives no key twice, which readers would take differently.
        def unrepeated[@r](value: JsonValueHandle[r]) -> bool can[Abort.Panic]:
            json_handle_is_object(value) and (all index in 0..<json_handle_object_len(value) where first_with_key(value, index))

        def first_with_key[@r](value: JsonValueHandle[r], index: i64) -> bool:
            key: sview = try json_handle_key_at(value, index) else return false
            json_handle_index_of(value, key) == index
