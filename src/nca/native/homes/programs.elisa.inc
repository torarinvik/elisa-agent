"""Running other programs, such as `git`, for what they write."""
include "./hosts.elisa.inc"
include "std:elisacore_program.elisa"

# What a program answered, and what it wrote. Its error messages come where it failed.
struct ToldProgram:
    status: i64
    text: darray[u8]

module HomePrograms:
    private:
        # The status by which a shell says that it cannot start a program.
        const Unstarted: i64 = 127

        # An empty file of its own for what a program writes.
        def scratch() -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            name: mutable darray[u8] =
                folder: mutable darray[u8] = Program::temporary_folder()
                folder <- folder.extend("elisa-agent\0"[:])
                PosixFile::temporary_name(HomeFiles::named(folder[:]))
            _ =
                stream: mutable heap void& = get PosixFile::create_temporary(name[:]) else raise HomeError.File
                fclose(stream)
            name

        def trimmed(text: view[u8]) -> darray[u8] can[Memory.Allocate]:
            while end > 0 and (text[end - 1] == 32 or (text[end - 1] >= 9 and text[end - 1] <= 13)) |end: usize = text.len| -> text[:end].clone():
                end <- end - 1

        # What a program answered, given files for what it writes and for its error messages.
        def read_back(status: i64, output: view[u8], errors: view[u8]) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            written: darray[u8] = try DigestFiles::contents(output if status == 0 else errors) else raise HomeError.File
            ToldProgram{status: status, text: trimmed(written[:])}

    public:
        # An empty folder of its own that only this user may use, by its path without a nought.
        def workshop() -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            name: darray[u8] = try scratch()
            _ = unlink(&name[0])
            raise HomeError.File if not (try HomeFiles::made(name[:], HomeFiles::Private))
            name[:name.count - 1].clone()

        # Leaves a text that says why, for whoever is told that something was refused.
        def refuse(said: mutable darray[u8]&, parts: view[sview]) -> void error[HomeError] can[Memory.Allocate]:
            said.extend(joined(parts)[:])
            raise HomeError.Refused

        def joined(parts: view[sview]) -> darray[u8] can[Memory.Allocate]:
            for part in parts |text: darray[u8] = []| -> text:
                text.extend(part[:])

        def decimal(number: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = decimal(number / 10) if number >= 10 else []
            text <- text.push(48 + (number % 10).u8())
            text

        # Runs a program, and answers what it wrote without the space at its end.
        def told(arguments: view[sview]) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try told_within(arguments, AgentHosts::unlimited())

        # The same, where a program that cannot be started counts as one that failed and says so.
        def tried(arguments: view[sview]) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            catch told(arguments):
                done: done
                error reason:
                    raise reason if reason != HomeError.Program
                    ToldProgram{status: Unstarted, text: joined([arguments[0], " is needed and cannot be started"][:])}

        # Runs a program that has to succeed. Otherwise what it wrote as an error follows PARTS.
        def needed(said: mutable darray[u8]&, arguments: view[sview], parts: view[sview]) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            done: ToldProgram = try tried(arguments)
            if done.status != 0:
                said.extend(joined(parts)[:])
                try refuse(said, [done.text[:].sview()][:])
            done.text

        # The same with a file that the program may not let outgrow a limit.
        def told_within(arguments: view[sview], limit: FileLimit) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            output: darray[u8] = try scratch()
            defer block:
                _ = unlink(&output[0])
            errors: darray[u8] = try scratch()
            defer block:
                _ = unlink(&errors[0])
            status: i64 =
                unchanged: darray[EnvironmentChange] = []
                try AgentHosts::ran(arguments, unchanged[:], output[:output.count - 1].sview(), errors[:errors.count - 1].sview(), limit)
            try read_back(status, output[:], errors[:])
