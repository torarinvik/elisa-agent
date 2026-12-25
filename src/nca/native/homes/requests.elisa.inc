"""What a line of arguments asks `elisa-agent` for."""
include "./files.elisa.inc"

# A package to add. The version is empty for the highest one, and so is the interpreter if none is named. The files are those
# wanted beside the required ones.
struct RequestedPackage:
    name: sview
    version: sview
    files: darray[sview]
    python: sview

# A host program comes with its arguments, a nought after each.
enum AgentRequest:
    Help
    Packages
    List
    Add(package: RequestedPackage)
    Create(name: sview)
    Export(name: sview)
    Install(lock: sview, name: sview)
    Spawn(name: sview, host: darray[u8])
    Resume(name: sview, instance: i64, host: darray[u8])

error UsageError:
    # There is no command, or none of its name.
    Command
    # The command lacks an argument.
    Missing
    # The command takes no such argument.
    Unknown
    # An instance is not a whole number.
    Number

# The value of an option, and how many words say it, which are none where another word stands.
struct OptionValue:
    value: sview
    words: usize

module AgentRequests:
    private:
        def host(words: view[sview]) -> darray[u8] error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Missing if words.len == 0 or (words.len == 1 and words[0] == "--")
            for word in words[(1 if words[0] == "--" else 0):] |host: darray[u8] = []| -> host:
                host.extend(word[:])
                host.push(0)

        # A word that is no option and stands alone.
        def alone(word: sview, before: sview) -> sview error[UsageError] can[Abort.Panic]:
            raise UsageError.Unknown if before.len > 0 or word.len == 0 or word[0] == 45
            word

        def installing(words: view[sview]) -> AgentRequest error[UsageError] can[Abort.Panic]:
            lock, name =
                while place < words.len |place: usize = 0, lock: sview = "", name: sview = ""| -> (lock, name):
                    named: OptionValue = try option(words[place:], "--name")
                    if named.words > 0:
                        name <- named.value
                    else:
                        lock <- try alone(words[place], lock)
                    place <- place + max(named.words, 1)
            raise UsageError.Missing if lock.len == 0 or name.len == 0
            AgentRequest.Install(lock, name)

        def adding(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            package, files, python =
                while place < words.len |place: usize = 0, package: sview = "", files: darray[sview] = [], python: sview = ""| -> (package, files, python):
                    file: OptionValue = try option(words[place:], "--with")
                    interpreter: OptionValue = try option(words[place:], "--python")
                    if file.words > 0:
                        files.push(file.value)
                    elif interpreter.words > 0:
                        python <- interpreter.value
                    else:
                        package <- try alone(words[place], package)
                    place <- place + max(max(file.words, interpreter.words), 1)
            sign: usize =
                for byte in package |length: usize = 0| -> length:
                    break if byte == 64
                    length <- length + 1
            raise UsageError.Missing if sign == 0 or sign + 1 == package.len
            AgentRequest.Add(RequestedPackage{name: package[0:sign], version: package[sign + 1:] if sign < package.len else "", files: files, python: python})

        # The words of a command that takes so many and no more.
        def exactly(words: view[sview], count: usize) -> view[sview] error[UsageError]:
            raise UsageError.Missing if words.len < count
            raise UsageError.Unknown if words.len > count
            words

        def resuming(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Missing if words.len < 2
            instance: i64 = try whole(words[1])
            AgentRequest.Resume(words[0], instance, (try host(words[2:])))

        def spawning(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Missing if words.len == 0
            AgentRequest.Spawn(words[0], (try host(words[1:])))

        # Whether help is asked for. What follows `--`, or the name of a host's agent, is the host's.
        def for_help(words: view[sview]) -> bool can[Abort.Panic]:
            own: usize = min(words.len, 2) if words[0] == "spawn" or words[0] == "resume" else words.len
            any word in words[:own] where word == "-h" or word == "--help"

    public:
        def whole(word: sview) -> i64 error[UsageError] can[Abort.Panic]:
            raise UsageError.Number if word.len == 0 or word.len > 18 or (any byte in word where byte < 48 or byte > 57)
            (number * 10 + (byte - 48).i64() for byte in word with number: i64 = 0)

        # Reads `NAME VALUE` or `NAME=VALUE` where the words begin.
        def option(words: view[sview], name: sview) -> OptionValue error[UsageError] can[Abort.Panic]:
            word: sview = words[0]
            if word == name:
                raise UsageError.Missing if words.len == 1
                return OptionValue{value: words[1], words: 2}
            stated: bool = word.len > name.len and word[0:name.len] == name and word[name.len] == 61
            OptionValue{value: word[name.len + 1:] if stated else "", words: 1 if stated else 0}

        def read(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Command if words.len == 0
            return AgentRequest.Help if for_help(words)
            rest: view[sview] = words[1:]
            match words[0]:
                "packages":
                    _ = try exactly(rest, 0)
                    AgentRequest.Packages
                "list":
                    _ = try exactly(rest, 0)
                    AgentRequest.List
                "add": try adding(rest)
                "create": AgentRequest.Create((try exactly(rest, 1))[0])
                "export": AgentRequest.Export((try exactly(rest, 1))[0])
                "install": try installing(rest)
                "spawn": try spawning(rest)
                "resume": try resuming(rest)
                _: raise UsageError.Command

        # Whether a request is about the packages that agents can be made of.
        def needs_packages(asked: AgentRequest) -> bool:
            match asked:
                AgentRequest.Packages: true
                AgentRequest.Create(_): true
                AgentRequest.Install(_, _): true
                AgentRequest.Spawn(_, _): true
                AgentRequest.Resume(_, _, _): true
                _: false

        # The agent or the package that a request names, or nothing.
        def name(asked: AgentRequest) -> sview:
            match asked:
                AgentRequest.Add(package): package.name
                AgentRequest.Create(name): name
                AgentRequest.Export(name): name
                AgentRequest.Install(_, name): name
                AgentRequest.Spawn(name, _): name
                AgentRequest.Resume(name, _, _): name
                _: ""

        # The path of the lock that a request names, or nothing.
        def lock(asked: AgentRequest) -> sview:
            match asked:
                AgentRequest.Install(lock, _): lock
                _: ""

        def reason(refusal: UsageError) -> sview:
            match refusal:
                UsageError.Command: "name a command"
                UsageError.Missing: "the command lacks an argument"
                UsageError.Unknown: "the command takes no such argument"
                UsageError.Number: "an instance is a whole number"

        def usage() -> darray[sview] can[Memory.Allocate]:
            ["usage: elisa-agent [-h] {packages,list,add,create,export,install,spawn,resume} ...\n\n",
             "Manage named agents.\n\n",
             "  packages                             list the expert packages that agents can be made of\n",
             "  list                                 list the agents in the agent home\n",
             "  add NAME[@VERSION]                   install an expert package from the index\n",
             "      --with BLOB                      also fetch this optional blob (repeatable)\n",
             "      --python PYTHON                  the interpreter to install it for\n",
             "  create NAME                          make an agent from those packages\n",
             "  export NAME                          print an agent's lock\n",
             "  install LOCK --name NAME             register an agent from a lock file\n",
             "  spawn NAME -- COMMAND ...            run a host program as a new instance\n",
             "  resume NAME INSTANCE -- COMMAND ...  run a host with an existing instance's state\n"]
