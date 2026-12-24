# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler, make
# and Elisa Learn's `src` folder, whose probability bounds are compiled in, and no Python:
#   make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 ELISA_LEARN_SOURCES=path/to/src BUILD=/tmp/elisa-agent
# The test also builds an expert library, which needs ELISA_RUNTIME_OBJ=path/to/elisacore_runtime.o.
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
$(if $(ELISA_LEARN_SOURCES),,$(error set ELISA_LEARN_SOURCES to the src folder of Elisa Learn))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I "$(ELISA_LEARN_SOURCES)"
SOURCES := $(wildcard *.elisa.inc */*.elisa.inc ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa ../public/*.elisa ../public/*/*.elisa ../evidence/*.elisa.inc ../ladder/*.elisa.inc ../asking/*.elisa.inc ../choosing/*.elisa.inc ../learning/*.elisa.inc ../learning/*/*.elisa.inc ../packages/*.elisa.inc ../libraries/*.elisa.inc ../retention/*.elisa.inc ../live/*.elisa.inc ../memory/*.elisa.inc ../planning_parts/*.elisa.inc ../planner/*.elisa.inc ../decoding_parts/*.elisa.inc ../runner/*.elisa.inc ../searches/*.elisa.inc ../signs/*.elisa.inc ../passing/*.elisa.inc ../teaching/*.elisa.inc ../credit/*.elisa.inc ../gaze/*.elisa.inc ../decoders/*.elisa.inc ../runtime/*.elisa.inc ../parts/*.elisa.inc ../discovery/*.elisa.inc ../relations/*.elisa.inc ../intervals/*.elisa.inc ../regions/*.elisa.inc ../features/*.elisa.inc ../policies/*.elisa.inc ../hypotheses/*.elisa.inc ../prototypes/*.elisa.inc ../vectors/*.elisa.inc ../acting/*.elisa.inc ../homes/*.elisa.inc)
vpath elisa_agent_%.elisa $(sort $(dir $(wildcard */*.elisa)))
SYSTEM := $(shell uname -s 2>/dev/null)
PARTS := planning decoding causes choosing retention batches blocks searches runs judging gating agreements discovery acting homes dispatch
OBJECTS := $(BUILD)/elisa_agent.o $(PARTS:%=$(BUILD)/elisa_agent_%.o)
HEADERS := $(OBJECTS:.o=.h)
LIBRARY := $(BUILD)/libelisa_agent$(if $(filter Darwin,$(SYSTEM)),.dylib,.so)
LINKED := $(if $(filter Darwin,$(SYSTEM)),otool -L,ldd)

.PHONY: library command test test-without-python
# Both also make the program that builds kernels and experts, which `python -m nca.native` runs.
library: $(LIBRARY) $(BUILD)/libelisa_agent.a $(HEADERS) builder

# The program that manages named agents.
command: $(BUILD)/elisa-agent builder
$(BUILD)/elisa-agent: ../homes/elisa_agent.elisa $(SOURCES)
	mkdir -p "$(BUILD)"
	"$(ELISAC)" $(FLAGS) -emit exe -o "$@" "$<"

$(OBJECTS): $(BUILD)/%.o: %.elisa $(SOURCES)
	mkdir -p "$(BUILD)"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$@" "$<"

$(HEADERS): $(BUILD)/%.h: %.elisa $(SOURCES)
	mkdir -p "$(BUILD)"
	"$(ELISAC)" $(FLAGS) -emit header -o "$@" "$<"

$(BUILD)/libelisa_agent.a: $(OBJECTS)
	$(AR) rcs "$@" $(^:%="%")

$(LIBRARY): $(OBJECTS)
	$(CC) -shared -o "$@" $(^:%="%") -lm

PROGRAMS := $(addprefix $(BUILD)/,consumer memory records histories packages learner inquiry relevance correspondence scene wholes programs agent revising plans follow goals planner decoding causes choosing retention batches blocks)
PROGRAMS += $(addprefix $(BUILD)/,searches teaching attempts credit gaze decoders runs judging gating parts machines agreements discovery)
PROGRAMS += $(addprefix $(BUILD)/,amending relations probes intervals regions features policies hypotheses prototypes vectors acquiring acting branches ways thinking askers graphs signs passing homes dispatch)
$(BUILD)/consumer: $(addprefix $(TESTS)/,asking.c judgement.c require.h)
$(PROGRAMS): $(BUILD)/%: $(TESTS)/%.c $(BUILD)/libelisa_agent.a $(HEADERS)
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" $(filter %.c %.a,$^) -lm -lpthread

# The expert libraries and the world that the tests ask. A loop opens all libraries of its folder.
NATIVE_TESTS := ../../../../tests/native
EXPERTS := $(addprefix $(BUILD)/,experts/described.so experts/expert.so experts/hesitant.so experts/learner.so \
	experts/ports.so experts/inquiry_world.so live/summing.so fitted/fitted.so routes/doubling.so routes/described.so \
	describers/describer.so)
$(BUILD)/experts/described.so: $(TESTS)/expert.elisa $(TESTS)/../described.elisa
$(BUILD)/experts/inquiry_world.so: ../../../../tests/learning/inquiry/inquiry_world.elisa
$(BUILD)/live/summing.so: $(NATIVE_TESTS)/live/summing.elisa
$(BUILD)/fitted/fitted.so: $(NATIVE_TESTS)/live/fitted.elisa
$(BUILD)/routes/doubling.so: $(TESTS)/doubling.elisa
$(BUILD)/routes/described.so: $(TESTS)/../described.elisa
$(BUILD)/describers/describer.so: $(NATIVE_TESTS)/describer.elisa
$(patsubst %,$(BUILD)/experts/%.so,expert hesitant judge learner ports): $(BUILD)/experts/%.so: $(NATIVE_TESTS)/%.elisa

# The Python tests alone ask the judge.
$(EXPERTS) $(BUILD)/experts/judge.so: $(wildcard ../abi/*.elisa)
	mkdir -p "$(@D)"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(@D).$(basename $(@F)).o" "$(firstword $(filter-out ../abi/%,$^))"
	$(CC) -shared -o "$@" "$(@D).$(basename $(@F)).o" $(if $(ELISA_RUNTIME_OBJ),"$(ELISA_RUNTIME_OBJ)") -lm

test: library command $(PROGRAMS) $(EXPERTS)
	rm -f "$(BUILD)"/store "$(BUILD)"/store.* "$(BUILD)"/experts/store "$(BUILD)"/experts/store.*
	rm -rf "$(BUILD)/installed"
	"$(BUILD)/consumer" "$(BUILD)/store"
	"$(BUILD)/memory" "$(BUILD)/store.memory"
	"$(BUILD)/records" "$(BUILD)/store.records"
	"$(BUILD)/histories" "$(BUILD)/store.histories"
	sh $(TESTS)/package.sh "$(BUILD)/installed" "$(BUILD)/experts/described.so"
	rm -rf "$(BUILD)/homes.kept"
	"$(BUILD)/homes" "$(BUILD)/installed" "$(BUILD)/homes.kept"
	sh $(TESTS)/command.sh "$(BUILD)/elisa-agent" "$(BUILD)/installed" "$(BUILD)/homes.managed"
	"$(BUILD)/packages" "$(BUILD)/installed"
	"$(BUILD)/programs" "$(BUILD)/experts/ports.so"
	"$(BUILD)/dispatch" "$(BUILD)/experts/ports.so"
	"$(BUILD)/inquiry" "$(BUILD)/experts/inquiry_world.so"
	"$(BUILD)/relevance"
	"$(BUILD)/correspondence"
	"$(BUILD)/scene"
	"$(BUILD)/wholes"
	"$(BUILD)/learner" "$(BUILD)/experts"
	"$(BUILD)/agent" "$(BUILD)/live" "$(BUILD)/store.agent"
	"$(BUILD)/revising" "$(BUILD)/fitted" "$(BUILD)/live" "$(NATIVE_TESTS)/live/loop_format_1.bin"
	"$(BUILD)/plans"
	"$(BUILD)/goals"
	"$(BUILD)/decoding"
	"$(BUILD)/causes"
	"$(BUILD)/choosing"
	"$(BUILD)/retention"
	rm -rf "$(BUILD)/kept" && mkdir -p "$(BUILD)/kept/library" "$(BUILD)/kept/parts" "$(BUILD)/kept/keys"
	"$(BUILD)/blocks" "$(BUILD)/kept/library" "$(BUILD)/kept/parts" "$(BUILD)/kept/keys"
	"$(BUILD)/batches" "$(BUILD)/routes" "$(BUILD)/describers/describer.so" "$(BUILD)/store.batches"
	"$(BUILD)/searches"
	"$(BUILD)/teaching"
	"$(BUILD)/attempts"
	"$(BUILD)/credit"
	"$(BUILD)/gaze"
	"$(BUILD)/decoders"
	"$(BUILD)/runs"
	"$(BUILD)/judging"
	"$(BUILD)/gating"
	"$(BUILD)/parts"
	"$(BUILD)/machines"
	"$(BUILD)/agreements"
	"$(BUILD)/discovery"
	"$(BUILD)/amending"
	"$(BUILD)/relations"
	"$(BUILD)/probes"
	"$(BUILD)/intervals"
	"$(BUILD)/regions"
	"$(BUILD)/features"
	"$(BUILD)/policies"
	"$(BUILD)/hypotheses"
	"$(BUILD)/graphs"
	"$(BUILD)/signs"
	"$(BUILD)/passing"
	"$(BUILD)/prototypes"
	"$(BUILD)/vectors"
	"$(BUILD)/acquiring"
	"$(BUILD)/acting"
	"$(BUILD)/branches"
	"$(BUILD)/ways"
	"$(BUILD)/thinking"
	"$(BUILD)/askers"
	"$(BUILD)/follow" "$(BUILD)/routes"
	"$(BUILD)/planner" "$(BUILD)/routes"
	for file in "$(LIBRARY)" "$(BUILD)/elisa-agent" $(PROGRAMS); do \
		$(LINKED) "$$file" > "$(BUILD)/linked" || exit 1; \
		if grep -i 'libpython\|Python\.framework' "$(BUILD)/linked"; then echo "$$file needs Python" >&2; exit 1; fi; \
	done

# Builds and tests the library anew while Python can neither start nor load. Elisa Learn keeps the script that
# withholds Python, beside its sources, and checks first that it stops programs that use it. The compiler's launcher
# would use Python to check that it is up to date, and is told not to.
WITHOUT_PYTHON := $(ELISA_LEARN_SOURCES)/../scripts/without_python.sh
test-without-python:
	"$(WITHOUT_PYTHON)" --self-test
	ELISA_ALLOW_STALE_STAGE1=1 "$(WITHOUT_PYTHON)" $(MAKE) --always-make test

# Debian and Ubuntu, as root: the same tests in a root folder that holds no Python at all. The first target also builds
# there, with the compiler installed in COMPILER, and so shows what building needs. The second runs what was built
# outside, in a root folder without any compiler, and so shows what running needs.
COMPILER ?= $(HOME)/.elisac
PYTHON_FREE_ROOT := $(ELISA_LEARN_SOURCES)/../scripts/python_free_root.sh
IN_ROOT = make -j4 -C "$(CURDIR)" test ELISA_LEARN_SOURCES="$(shell cd "$(ELISA_LEARN_SOURCES)" && pwd)" \
	BUILD="$(shell mkdir -p "$(BUILD)" && cd "$(BUILD)" && pwd)"
.PHONY: python-free-build python-free-run
python-free-build:
	"$(PYTHON_FREE_ROOT)" "$(COMPILER)" . "$(ELISA_LEARN_SOURCES)" "$(BUILD)" -- $(IN_ROOT)

python-free-run: test
	"$(PYTHON_FREE_ROOT)" none . "$(ELISA_LEARN_SOURCES)" "$(BUILD)" -- $(IN_ROOT)

include ../building/Makefile
