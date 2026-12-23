"""
What an agent consists of: the core and, for each package, its name, distribution, version and reference, as an
`agent.lock` holds them. A distribution or a version that is not known is empty here and null in the file.
"""
include "./files.elisa.inc"

module AgentLocks:
    private:
        def unit(output: mutable darray[u8], value: u32) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output <- output.extend("\\u"[:])
            for place in 0..<4 |output|:
                output <- output.push(HomeFiles::digit((value >> (12 - 4 * place.u32())) & 15))
            output

        def character(output: mutable darray[u8], scalar: u32) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            if scalar == 34 or scalar == 92:
                output <- output.push(92)
                output <- output.push(scalar.u8())
            elif scalar >= 32 and scalar < 127:
                output <- output.push(scalar.u8())
            elif scalar < 65536:
                output <- unit(output, scalar)
            else:
                output <- unit(output, 0xd800 + ((scalar - 65536) >> 10))
                output <- unit(output, 0xdc00 + ((scalar - 65536) & 1023))
            output

        # A JSON text in plain letters.
        def quoted(output: mutable darray[u8], text: view[u8]) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            output <- output.push(34)
            while place < text.len |output, place: usize = 0|:
                read = try Utf8::decoded(text[place:]) else raise HomeError.Lock
                output <- character(output, read.scalar)
                place <- place + read.width
            output <- output.push(34)
            output

        def field(output: mutable darray[u8], indent: sview, key: sview, text: view[u8], known: bool, last: bool) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            output <- output.extend(indent[:])
            output <- try quoted(output, key[:])
            output <- output.extend(": "[:])
            if known:
                output <- try quoted(output, text)
            else:
                output <- output.extend("null"[:])
            output <- output.extend("\n"[:] if last else ",\n"[:])
            output

        def key_of(column: usize) -> sview:
            match column:
                0: "name"
                1: "distribution"
                2: "version"
                _: "ref"

        def package(output: mutable darray[u8], listing: PackageListing&, place: usize) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            output <- output.extend("    {\n"[:])
            for column in 0..<PackageListings::Columns |output|:
                text: view[u8] = PackageListings::text(listing, place, column)
                output <- try field(output, "      ", key_of(column), text, column == 0 or column == 3 or text.len > 0, column == 3)
            output <- output.extend("    }"[:])
            output

        # What a lock says of a text, or that it does not know it.
        def told(output: mutable darray[u8], text: view[u8]) -> darray[u8] can[Memory.Allocate]:
            output <- output.extend(text if text.len > 0 else "None"[:])
            output

        def release(output: mutable darray[u8], listing: PackageListing&, place: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output <- told(output, PackageListings::text(listing, place, 1))
            output <- output.push(32)
            output <- told(output, PackageListings::text(listing, place, 2))
            output

        def same(wanted: PackageListing&, place: usize, held: PackageListing&, other: usize, column: usize) -> bool can[Abort.Panic]:
            PackageListings::text(wanted, place, column).sview() == PackageListings::text(held, other, column).sview()

        def place_of(held: PackageListing&, wanted: PackageListing&, place: usize) -> usize? can[Abort.Panic]:
            for back in 1..=PackageListings::count(held):
                return PackageListings::count(held) - back if same(wanted, place, held, PackageListings::count(held) - back, 0)
            null

        # Whether a package held has the distribution and the version that a lock wants.
        def released(wanted: PackageListing&, place: usize, held: PackageListing&, other: usize) -> bool can[Abort.Panic]:
            same(wanted, place, held, other, 1) and same(wanted, place, held, other, 2)

        # Why a package is not as a lock wants it, where one of its name is held and where none is.
        def differing(output: mutable darray[u8], wanted: PackageListing&, place: usize, held: PackageListing&, other: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output <- output.extend("package "[:])
            output <- output.extend(PackageListings::text(wanted, place, 0))
            if released(wanted, place, held, other):
                output <- output.extend(" gives "[:])
                output <- output.extend(PackageListings::text(held, other, 3))
                output <- output.extend(", the lock needs "[:])
                output <- output.extend(PackageListings::text(wanted, place, 3))
            else:
                output <- output.extend(" is "[:])
                output <- release(output, held, other)
                output <- output.extend(", the lock needs "[:])
                output <- release(output, wanted, place)
            output <- output.push(10)
            output

        def absent(output: mutable darray[u8], wanted: PackageListing&, place: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output <- output.extend("package "[:])
            output <- output.extend(PackageListings::text(wanted, place, 0))
            output <- output.extend(" ("[:])
            output <- release(output, wanted, place)
            output <- output.extend(") is not installed\n"[:])
            output

        def difference(output: mutable darray[u8], wanted: PackageListing&, place: usize, held: PackageListing&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            if place_of(held, wanted, place) is other:
                return output if released(wanted, place, held, other) and same(wanted, place, held, other, 3)
                output <- differing(output, wanted, place, held, other)
            else:
                output <- absent(output, wanted, place)
            output

        def core_of[@r](text: sview) -> darray[u8] error[HomeError] can[Abort.Panic, Memory.Allocate, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](text) can Global{Read,Write}
            raise HomeError.Lock if document.code != JsonErrorCode.OK
            catch versioned(json_handle_from_result(document)):
                version: version
                error _: raise HomeError.Lock

        def versioned[@r](lock: JsonValueHandle[r]) -> darray[u8] error[JsonAccessError] can[Abort.Panic, Memory.Allocate]:
            version: sview = try json_handle_as_string(try json_handle_get((try json_handle_get(lock, "core")), "version"))
            version[:].clone()

    public:
        # The file of a lock: the core's name and version, and the packages.
        def spelled(core: view[u8], version: view[u8], listing: PackageListing&) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            output: mutable darray[u8] = []
            output <- output.extend("{\n  \"elisa-agent-lock\": 1,\n  \"core\": {\n"[:])
            output <- try field(output, "    ", "name", core, true, false)
            output <- try field(output, "    ", "version", version, true, true)
            output <- output.extend("  },\n  \"packages\": ["[:])
            for place in 0..<PackageListings::count(listing) |output|:
                output <- output.extend("\n"[:] if place == 0 else ",\n"[:])
                output <- try package(output, listing, place)
            output <- output.extend("]\n}\n"[:] if PackageListings::count(listing) == 0 else "\n  ]\n}\n"[:])
            output

        def read(path: view[u8]) -> PackageListing error[HomeError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            raise HomeError.File if not HomeFiles::there(path)
            try (PackageListings::read(path) can Global{Read,Write}) else raise HomeError.Lock

        # The version of the core that the lock at a path names.
        def core(path: view[u8]) -> darray[u8] error[HomeError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            bytes: darray[u8] = try DigestFiles::contents(path) else raise HomeError.File
            raise HomeError.Lock if not Utf8::valid(bytes[:])
            try (core_of(bytes[:].sview()) can Global{Read,Write})

        # Why the packages held cannot run what a lock wants, a line for each reason. Those beyond the lock are none.
        def differences(core: view[u8], wanted_core: view[u8], held_core: view[u8], wanted: PackageListing&, held: PackageListing&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output: mutable darray[u8] = []
            if wanted_core.sview() != held_core.sview():
                parts: darray[sview] = ["core ", core.sview(), " is ", held_core.sview(), ", the lock needs ", wanted_core.sview(), "\n"]
                for part in parts |output|:
                    output <- output.extend(part[:])
            for place in 0..<PackageListings::count(wanted) |output|:
                output <- difference(output, wanted, place, held)
            output
