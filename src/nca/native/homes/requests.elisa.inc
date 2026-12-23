"""What a line of arguments asks `elisa-agent` for."""
include "./files.elisa.inc"

enum AgentAction:
    Help
    Packages
    List
    Create
    Export
    Install
    Spawn
    Resume

error UsageError:
    # There is no command, or none of its name.
    Command
    # The command lacks an argument.
    Missing
    # The command takes no such argument.
    Unknown
    # An instance is not a whole number.
    Number

struct AgentRequest:
    action: AgentAction
    # The agent, and the path of a lock to install.
    name: sview
    lock: sview
    instance: i64
    # The host program and its arguments, each with a nought.
    host: darray[u8]

module AgentRequests:
    private:
        def action(word: sview) -> AgentAction error[UsageError]:
            match word:
                "-h": AgentAction.Help
                "--help": AgentAction.Help
                "packages": AgentAction.Packages
                "list": AgentAction.List
                "create": AgentAction.Create
                "export": AgentAction.Export
                "install": AgentAction.Install
                "spawn": AgentAction.Spawn
                "resume": AgentAction.Resume
                _: raise UsageError.Command

        def whole(word: sview) -> i64 error[UsageError] can[Abort.Panic]:
            raise UsageError.Number if word.len == 0 or word.len > 18 or (any byte in word where byte < 48 or byte > 57)
            (number * 10 + (byte - 48).i64() for byte in word with number: i64 = 0)

        def host(words: view[sview]) -> darray[u8] error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Missing if words.len == 0 or (words.len == 1 and words[0] == "--")
            for word in words[(1 if words[0] == "--" else 0):] |host: darray[u8] = []| -> host:
                host.extend(word[:])
                host.push(0)

        # The lock and the name of `install`, in either order.
        def installing(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            lock, name =
                while place < words.len |place: usize = 0, lock: sview = "", name: sview = ""| -> (lock, name):
                    if words[place] == "--name":
                        raise UsageError.Missing if place + 1 == words.len
                        name <- words[place + 1]
                        place <- place + 2
                    elif words[place].len > 7 and words[place][0:7] == "--name=":
                        name <- words[place][7:]
                        place <- place + 1
                    else:
                        raise UsageError.Unknown if lock.len > 0
                        lock <- words[place]
                        place <- place + 1
            raise UsageError.Missing if lock.len == 0 or name.len == 0
            AgentRequest{action: AgentAction.Install, name: name, lock: lock, instance: 0, host: []}

    public:
        def read(words: view[sview]) -> AgentRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            raise UsageError.Command if words.len == 0
            asked: AgentAction = try action(words[0])
            return try installing(words[1:]) if asked == AgentAction.Install
            named: usize = 0 if asked == AgentAction.Help or asked == AgentAction.Packages or asked == AgentAction.List else (2 if asked == AgentAction.Resume else 1)
            hosted: bool = asked == AgentAction.Spawn or asked == AgentAction.Resume
            raise UsageError.Missing if words.len < named + 1
            raise UsageError.Unknown if not hosted and words.len > named + 1
            AgentRequest{action: asked, name: words[1] if named > 0 else "", lock: "", instance: (try whole(words[2])) if named == 2 else 0, host: (try host(words[named + 1:])) if hosted else []}

        def reason(refusal: UsageError) -> sview:
            match refusal:
                UsageError.Command: "name a command"
                UsageError.Missing: "the command lacks an argument"
                UsageError.Unknown: "the command takes no such argument"
                UsageError.Number: "an instance is a whole number"

        def usage() -> darray[sview] can[Memory.Allocate]:
            ["usage: elisa-agent [-h] {packages,list,create,export,install,spawn,resume} ...\n\n",
             "Manage named agents.\n\n",
             "  packages                             list the expert packages of the folders in ELISA_AGENT_PACKAGES\n",
             "  list                                 list the agents in the agent home\n",
             "  create NAME                          make an agent from those packages\n",
             "  export NAME                          print an agent's lock\n",
             "  install LOCK --name NAME             register an agent from a lock file\n",
             "  spawn NAME -- COMMAND ...            run a host program as a new instance\n",
             "  resume NAME INSTANCE -- COMMAND ...  run a host with an existing instance's state\n"]
