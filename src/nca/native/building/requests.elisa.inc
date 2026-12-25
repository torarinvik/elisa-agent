"""What a line of arguments asks the build program for."""
include "../homes/requests.elisa.inc"

# What to tell instead of building.
const enum BuildQuestion of u8:
    None = 0
    Help = 1
    # The compiler and its run-time object, as assignments to the variables that name them.
    Tools = 2
    # The words with which the core compiles all native code.
    Flags = 3

struct BuildRequest:
    question: mutable BuildQuestion
    # What the line chose, or nothing.
    compiler: mutable sview
    runtime: mutable sview
    learn: mutable sview
    python: mutable sview
    expert: mutable sview
    output: mutable sview
    # Kernels by name, packages by name, and kernels by the path of their source.
    names: mutable darray[sview]
    packages: mutable darray[sview]
    sources: mutable darray[sview]
    # Whether to build what did not change too.
    again: mutable bool
    # How many products to make at once, or 0 for as many as the machine has fast cores.
    jobs: mutable usize

module BuildRequests:
    private:
        const Options: sview[10] = ["--compiler", "--runtime", "--learn", "--python", "--expert", "--output", "--package", "--source", "--jobs", "--show"]

        const Again: sview = "--rebuild"

        struct ReadOption:
            option: sview
            value: sview
            words: usize

        # The option that a line begins with. A word that is none has no words.
        def option(words: view[sview]) -> ReadOption error[UsageError] can[Abort.Panic]:
            for name in Options[:]:
                read: OptionValue = try AgentRequests::option(words, name)
                return ReadOption{option: name, value: read.value, words: read.words} if read.words > 0
            ReadOption{option: "", value: "", words: 0}

        def question(word: sview) -> BuildQuestion error[UsageError]:
            match word:
                "tools": BuildQuestion.Tools
                "flags": BuildQuestion.Flags
                _: raise UsageError.Unknown

        def above_nought(word: sview) -> usize error[UsageError] can[Abort.Panic]:
            number: i64 = try AgentRequests::whole(word)
            raise UsageError.Number if number == 0
            number.usize()

        def empty(question: BuildQuestion) -> BuildRequest:
            BuildRequest{question: question, compiler: "", runtime: "", learn: "", python: "", expert: "", output: "", names: [], packages: [], sources: [], again: false, jobs: 0}

        def noted(request: mutable BuildRequest, read: ReadOption) -> BuildRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            match read.option:
                "--compiler": request.compiler <- read.value
                "--runtime": request.runtime <- read.value
                "--learn": request.learn <- read.value
                "--python": request.python <- read.value
                "--expert": request.expert <- read.value
                "--output": request.output <- read.value
                "--package": request.packages.push(read.value)
                "--source": request.sources.push(read.value)
                "--jobs": request.jobs <- try above_nought(read.value)
                _: request.question <- try question(read.value)
            request

    public:
        # Of an option that is given twice the last one holds, save for packages and sources, which all count.
        def read(words: view[sview]) -> BuildRequest error[UsageError] can[Memory.Allocate, Abort.Panic]:
            return empty(BuildQuestion.Help) if any word in words where word == "-h" or word == "--help"
            request, _ =
                while place < words.len |request: mutable BuildRequest = empty(BuildQuestion.None), place: usize = 0| -> (request, place):
                    read: ReadOption = try option(words[place:])
                    if read.words > 0:
                        request <- try noted(request, read)
                    elif words[place] == Again:
                        request.again <- true
                    else:
                        raise UsageError.Unknown if sview_starts_with(words[place], "-")
                        request.names.push(words[place])
                    place <- place + max(read.words, 1)
            request

        def usage() -> sview:
            "usage: python -m nca.native [-h] [--compiler COMPILER] [--package PACKAGE] [--expert EXPERT] [--runtime RUNTIME]\n                            [--output OUTPUT] [--learn LEARN] [--python PYTHON] [--source SOURCE] [--show {tools,flags}]\n                            [--jobs JOBS] [--rebuild] [names ...]\n"

        def help() -> sview:
            "\nBuild the native kernels whose sources, compiler, flags or Python changed since they were built.\n\n  names                 kernels by name or package path (default: all except old_stores, which needs SQLite)\n  --compiler COMPILER   the Elisa stage1 compiler (default: ELISA_STAGE1, or elisac-stage1 on PATH)\n  --package PACKAGE     installed package whose kernels and standalone experts to build, each expert beside its source\n                        (repeatable; default: nca.native)\n  --expert EXPERT       standalone expert source\n  --runtime RUNTIME     matching Elisa runtime object for standalone experts (default: ELISA_RUNTIME_OBJ, or the one\n                        installed with the compiler)\n  --output OUTPUT       standalone shared library path\n  --learn LEARN         Elisa Learn's Elisa source folder (default: ELISA_LEARN_SOURCES)\n  --python PYTHON       the interpreter to build kernels for, which finds the packages (default: python3)\n  --source SOURCE       the source of a kernel to build beside it (repeatable)\n  --jobs JOBS           how many kernels to build at once (default: as many as the machine has fast cores, up to 8)\n  --show {tools,flags}  tell the compiler and its runtime object, or the words that native code is compiled with,\n                        with --package also those that the package's own sources need\n  --rebuild             build what did not change too\n"
