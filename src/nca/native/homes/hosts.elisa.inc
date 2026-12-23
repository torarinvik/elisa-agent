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

module AgentHosts:
    private:
        # Take the lock or answer at once.
        const ExclusiveNow: i32 = 6
        const Minute: u32 = 60000

        # Opens the file that the program inherits, and takes the lock on it.
        def leased(state: view[u8]) -> heap void& error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            path: darray[u8] = DigestFiles::joined(state[:state.len - 1], ".host.lock"[:])
            lease: mutable heap void& = get fopen(&path[0], "ab") else raise HomeError.File
            if flock(fileno(lease), ExclusiveNow) != 0:
                _ = fclose(lease)
                raise HomeError.Running
            lease

        def waited(child: Child) -> i64 can[Blocking.IO, Thread.Sleep, Abort.Panic]:
            children: mutable Child[1] = [child]
            while true |children, ended: i64 = 0| -> ended:
                ended <-
                    found: EndedChild = get ChildProcesses::first_ended(children[:], Minute) else continue
                    match found.end:
                        ProcessEnd.Exited(status): status.i64()
                        ProcessEnd.Signalled(signal): -signal.i64()
                break

        # How a program ended, or null if it could not be started.
        def ended(group: ChildGroup[Held]&, command: ProcessCommand&) -> i64? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic]:
            catch ChildProcesses::start(group, command):
                child: waited(child)
                error _: null

        def closed(group: ChildGroup[Held], status: i64?) -> i64 error[HomeError]:
            ChildProcesses::close(move group)
            get status else raise HomeError.Program

        def ran(arguments: view[sview], changes: view[EnvironmentChange]) -> i64 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic]:
            group: ChildGroup[Held] = try ChildProcesses::group() else raise HomeError.Program
            status: i64? =
                command: ProcessCommand = ProcessCommand{arguments: arguments, changes: changes, output: "", errors: "", requests: StopRequests::usual()}
                ended(&group, &command)
            try closed(move group, status)

        # The texts of a row, each of which ends with a nought.
        def separated(texts: view[u8]) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
            for place, byte in texts.enumerate() |parts: darray[sview] = [], start: usize = 0| -> parts:
                if byte == 0:
                    parts.push(texts[start:place].sview())
                    start <- place + 1

    public:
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
            try ran(separated(arguments)[:], changes[:])
