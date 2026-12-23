# The runner's command line.
module RunnerCommand:
    public:
        def started(argc: i64, argv: mutable void&) -> i64 error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise RunnerError.Usage if argc < 2 or argc > 3
            arguments: mutable cstr&& = argv.cast[mutable cstr&&]
            limit: i64 = (try counted(arguments[2].cast[cstr])) if argc == 3 else -1
            try Runner::run(arguments[1].cast[cstr], limit) can Global{Read,Write}

    private:
        # The number of batches a command-line argument names: decimal digits only.
        def counted(argument: cstr) -> i64 error[RunnerError] can[Abort.Panic, Unsafe.PointerCast]:
            text: sview = argument[:]
            raise RunnerError.Usage if text.len == 0 or text.len > 18
            for byte in text |count: mutable i64 = 0| -> count:
                raise RunnerError.Usage if byte < 48 or byte > 57
                count <- 10 * count + (byte - 48).i64()

def main(argc: i64, argv: mutable void&) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    catch (RunnerCommand::started(argc, argv) can Global{Read,Write}):
        _:
            0
        error failure:
            (failure.i64() + 1).i32()
