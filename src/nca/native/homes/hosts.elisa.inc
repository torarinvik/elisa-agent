"""
Running a program on an instance of an agent. While it runs, and until the last program that it started has ended, a lock on
a file in the instance's folder keeps others from it. A program that another thread of this process starts meanwhile takes
part in the lock too. The program finds four variables in its environment:

    ELISA_AGENT_NAME     the agent
    ELISA_AGENT_LOCK     the path of its lock
    ELISA_AGENT_STORE    the folder of every agent's objects
    ELISA_AGENT_STATE    the folder of the instance
"""
include "./agents.elisa.inc"
include "std:elisacore_processes.elisa"

# A file that a program writes, by its path with a nought, and how large it may become. Without a path there is no limit.
struct FileLimit:
    path: view[u8]
    most: i64

module AgentHosts:
    private:
        # Take the lock or answer at once.
        const ExclusiveNow: i32 = 6
        const Minute: u32 = 60000
        # How often to look at a file with a limit, and how long a program has to stop once it is too large.
        const Look: u32 = 200
        const Farewell: u32 = 1000
        # A program that was asked to stop ends by this signal.
        const Stopped: i64 = -15

        # Opens the file that the program inherits, and takes the lock on it.
        def leased(state: view[u8]) -> heap void& error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            path: darray[u8] = DigestFiles::joined(state[:state.len - 1], ".host.lock"[:])
            lease: mutable heap void& = get fopen(&path[0], "ab") else raise HomeError.File
            if flock(fileno(lease), ExclusiveNow) != 0:
                _ = fclose(lease)
                raise HomeError.Running
            lease

        def exceeded(limit: FileLimit) -> bool can[Blocking.IO, Unsafe.PointerCast]:
            return false if limit.path.len == 0
            size: i64 = try file_size(HomeFiles::named(limit.path)) else 0
            size > limit.most

        def number_of(end: ProcessEnd) -> i64:
            match end:
                ProcessEnd.Exited(status): status.i64()
                ProcessEnd.Signalled(signal): -signal.i64()

        def waited(child: Child, limit: FileLimit) -> i64 can[Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            children: mutable Child[1] = [child]
            while true |children, ended: i64 = Stopped| -> ended:
                if ChildProcesses::first_ended(children[:], Minute if limit.path.len == 0 else Look) is found:
                    ended <- number_of(found.end)
                    break
                if exceeded(limit):
                    ChildProcesses::stop(children[:], Farewell)
                    break

        # How a program ended, or null if it could not be started.
        def ended(group: ChildGroup[Held]&, command: ProcessCommand&, limit: FileLimit) -> i64? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            catch ChildProcesses::start(group, command):
                child: waited(child, limit)
                error _: null

        def closed(group: ChildGroup[Held], status: i64?) -> i64 error[HomeError]:
            ChildProcesses::close(move group)
            get status else raise HomeError.Program

    public:
        def unlimited() -> FileLimit:
            FileLimit{path: ""[:], most: 0}

        # Runs a program and answers the status that it ended with, or less than 0 for the signal that ended it. What it
        # writes goes to files, or where this program's own goes if they have no name. It is stopped once a file outgrows
        # its limit.
        def ran(arguments: view[sview], changes: view[EnvironmentChange], output: sview, errors: sview, limit: FileLimit) -> i64 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            group: ChildGroup[Held] = try ChildProcesses::group() else raise HomeError.Program
            status: i64? =
                command: ProcessCommand = ProcessCommand{arguments: arguments, changes: changes, output: output, errors: errors, requests: StopRequests::usual()}
                ended(&group, &command, limit)
            try closed(move group, status)

        # Runs a program, its path or name and its arguments each with a nought, on a new instance of an agent or on the one
        # numbered. Answers the status that it ended with, or less than 0 for the signal that ended it.
        def run(home: view[u8], name: view[u8], number: i64, arguments: view[u8]) -> i64 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.Program if arguments.len == 0 or arguments[arguments.len - 1] != 0
            state: darray[u8] = try AgentHomes::reserved(home, name, number)
            lease: mutable heap void& = try leased(state[:])
            defer block:
                _ = fclose(lease)
            lock: darray[u8] = try AgentHomes::lock(home, name)
            store: darray[u8] = DigestFiles::joined(home, "store"[:])
            changes: darray[EnvironmentChange] = [
                EnvironmentChange{name: "ELISA_AGENT_NAME", value: name.sview()},
                EnvironmentChange{name: "ELISA_AGENT_LOCK", value: lock[:lock.count - 1].sview()},
                EnvironmentChange{name: "ELISA_AGENT_STORE", value: store[:store.count - 1].sview()},
                EnvironmentChange{name: "ELISA_AGENT_STATE", value: state[:state.count - 1].sview()}]
            try ran(HomeFiles::separated(arguments)[:], changes[:], "", "", unlimited())
