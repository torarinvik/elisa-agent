# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler, make
# and Elisa Learn's `src` folder, whose probability bounds are compiled in, and no Python:
#   make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 ELISA_LEARN_SOURCES=path/to/src BUILD=/tmp/elisa-agent
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
$(if $(ELISA_LEARN_SOURCES),,$(error set ELISA_LEARN_SOURCES to the src folder of Elisa Learn))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I "$(ELISA_LEARN_SOURCES)"
SOURCES := elisa_agent.elisa $(wildcard *.elisa.inc ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa ../evidence/*.elisa.inc ../ladder/*.elisa.inc ../asking/*.elisa.inc ../learning/*.elisa.inc ../packages/*.elisa.inc ../libraries/*.elisa.inc ../retention/*.elisa.inc)
SYSTEM := $(shell uname -s 2>/dev/null)
LIBRARY := $(BUILD)/libelisa_agent$(if $(filter Darwin,$(SYSTEM)),.dylib,.so)
LINKED := $(if $(filter Darwin,$(SYSTEM)),otool -L,ldd)

.PHONY: library test test-without-python
library: $(LIBRARY) $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h

$(BUILD)/elisa_agent.o: $(SOURCES)
	mkdir -p "$(BUILD)"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$@" "$<"

$(BUILD)/elisa_agent.h: $(SOURCES)
	mkdir -p "$(BUILD)"
	"$(ELISAC)" $(FLAGS) -emit header -o "$@" "$<"

$(BUILD)/libelisa_agent.a: $(BUILD)/elisa_agent.o
	$(AR) rcs "$@" "$<"

$(LIBRARY): $(BUILD)/elisa_agent.o
	$(CC) -shared -o "$@" "$<" -lm

PROGRAMS := $(addprefix $(BUILD)/,consumer packages learner inquiry programs)
$(BUILD)/consumer: $(addprefix $(TESTS)/,asking.c judgement.c require.h)
$(PROGRAMS): $(BUILD)/%: $(TESTS)/%.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" $(filter %.c %.a,$^) -lm -lpthread

# The expert libraries and the world that the tests ask.
EXPERTS := $(addprefix $(BUILD)/experts/,described.so expert.so hesitant.so learner.so ports.so inquiry_world.so)
define compile_expert
	mkdir -p "$(BUILD)/experts"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(basename $@).o" "$<"
	$(CC) -shared -o "$@" "$(basename $@).o" -lm
endef
$(BUILD)/experts/described.so: $(TESTS)/expert.elisa $(TESTS)/../described.elisa ../abi/manifest.elisa
	$(compile_expert)

$(BUILD)/experts/inquiry_world.so: ../../../../tests/learning/inquiry/inquiry_world.elisa
	$(compile_expert)

$(BUILD)/experts/%.so: ../../../../tests/native/%.elisa
	$(compile_expert)

test: library $(PROGRAMS) $(EXPERTS)
	rm -f "$(BUILD)"/store "$(BUILD)"/store.* "$(BUILD)"/experts/store "$(BUILD)"/experts/store.*
	rm -rf "$(BUILD)/installed"
	"$(BUILD)/consumer" "$(BUILD)/store"
	sh $(TESTS)/package.sh "$(BUILD)/installed" "$(BUILD)/experts/described.so"
	"$(BUILD)/packages" "$(BUILD)/installed"
	"$(BUILD)/programs" "$(BUILD)/experts/ports.so"
	"$(BUILD)/inquiry" "$(BUILD)/experts/inquiry_world.so"
	"$(BUILD)/learner" "$(BUILD)/experts"
	for file in "$(LIBRARY)" $(PROGRAMS); do \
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
