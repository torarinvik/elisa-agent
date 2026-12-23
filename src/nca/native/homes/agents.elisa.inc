"""
The home of named agents:

    agents/NAME/agent.lock   what the agent consists of
    agents/NAME/instances/   a folder of state per instance, by number

Paths and names come without a nought.
"""
include "./locks.elisa.inc"

module AgentHomes:
    private:
        const LongestName: usize = 64

        def plain(byte: u8) -> bool:
            (byte >= 97 and byte <= 122) or (byte >= 48 and byte <= 57)

        def agent(home: view[u8], name: view[u8], part: sview) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            raise HomeError.Name if not valid(name)
            pieces: darray[sview] = ["/agents/", name.sview(), "/", part, "\0"]
            for piece in pieces |path: darray[u8] = home.clone()| -> path:
                path.extend(piece[:])

        # The number that a name of decimal digits is, or 0.
        def numbered(name: sview) -> i64:
            return 0 if name.len > 18 or (any byte in name where byte < 48 or byte > 57)
            (number * 10 + (byte - 48).i64() for byte in name with number: i64 = 0)

        def highest(instances: view[u8]) -> i64 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            directory: Directory = try Directories::open(HomeFiles::named(instances)) else raise HomeError.File
            defer block:
                _ = Directories::close(directory)
            while true |most: i64 = 0| -> most:
                name: sview = get Directories::next(directory) else break
                most <- numbered(name) if numbered(name) > most else most

        def instance(instances: view[u8], number: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            path: mutable darray[u8] = instances[:instances.len - 1].clone()
            path <- path.push(47)
            path <- digits(path, number)
            path <- path.push(0)
            path

        def digits(output: mutable darray[u8], number: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            output <- digits(output, number / 10) if number >= 10 else output
            output <- output.push(48 + (number % 10).u8())
            output

        # Makes the folder of the instance after the highest. Another program may make one of its number meanwhile.
        def fresh(instances: view[u8]) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            while true |number: i64 = (try highest(instances)) + 1, state: darray[u8] = []| -> state:
                state <- instance(instances, number)
                break if try HomeFiles::made(state[:], HomeFiles::Private)
                number <- number + 1

    public:
        # Whether an agent may have a name: up to 64 small letters, digits, full stops, underscores and hyphens, of which
        # the first is a letter or a digit.
        def valid(name: view[u8]) -> bool can[Abort.Panic]:
            name.len > 0 and name.len <= LongestName and plain(name[0]) and (all byte in name where plain(byte) or byte == 46 or byte == 95 or byte == 45)

        # The path, with its nought, of an agent's lock.
        def lock(home: view[u8], name: view[u8]) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            try agent(home, name, "agent.lock")

        # Puts an agent into the home. An earlier one of its name is refused.
        def registered(home: view[u8], name: view[u8], content: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            path: darray[u8] = try lock(home, name)
            raise HomeError.Taken if HomeFiles::there(path[:])
            try HomeFiles::folder(HomeFiles::ended(path[:path.count - "/agent.lock".len - 1])[:])
            try HomeFiles::written(path[:], content, HomeFiles::Written)

        # The names of the agents in a home in ascending order, each with a nought.
        def names(home: view[u8]) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for name in try agents(home, DigestFiles::joined(home, "agents"[:])[:]) |output: darray[u8] = []| -> output:
                output.extend(name[:])
                output.push(0)

        # The folder of a new instance of an agent, or of the one numbered, with its nought.
        def reserved(home: view[u8], name: view[u8], number: i64) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.NoAgent if not HomeFiles::there((try lock(home, name))[:])
            state: darray[u8] =
                instances: darray[u8] = try agent(home, name, "instances")
                try HomeFiles::folder(instances[:])
                return try fresh(instances[:]) if number == 0
                instance(instances[:], number)
            raise HomeError.NoInstance if number < 1 or not HomeFiles::there(state[:])
            state

    private:
        def agents(home: view[u8], folder: view[u8]) -> darray[darray[u8]] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return [] if not HomeFiles::there(folder)
            directory: Directory = try Directories::open(HomeFiles::named(folder)) else raise HomeError.File
            defer block:
                _ = Directories::close(directory)
            found: mutable darray[darray[u8]] =
                while true |found: darray[darray[u8]] = []| -> found:
                    name: sview = get Directories::next(directory) else break
                    found.push(name[:].clone()) if valid(name[:]) and HomeFiles::there((try lock(home, name[:]))[:])
            sort[darray[u8]](found, before)
            found

        def before(left: darray[u8], right: darray[u8]) -> bool can[Abort.Panic]:
            CanonicalJson::before(left[:], right[:])
