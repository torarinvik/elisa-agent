# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler, make
# and Elisa Learn's `src` folder, whose probability bounds are compiled in, and no Python:
#   make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 ELISA_LEARN_SOURCES=path/to/src BUILD=/tmp/elisa-agent
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
$(if $(ELISA_LEARN_SOURCES),,$(error set ELISA_LEARN_SOURCES to the src folder of Elisa Learn))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I "$(ELISA_LEARN_SOURCES)"
SOURCES := elisa_agent.elisa $(wildcard *.elisa.inc ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa ../evidence/*.elisa.inc ../ladder/*.elisa.inc ../asking/*.elisa.inc ../learning/*.elisa.inc ../packages/*.elisa.inc ../libraries/*.elisa.inc)
SYSTEM := $(shell uname -s 2>/dev/null)
LIBRARY := $(BUILD)/libelisa_agent$(if $(filter Darwin,$(SYSTEM)),.dylib,.so)
LINKED := $(if $(filter Darwin,$(SYSTEM)),otool -L,ldd)

.PHONY: library test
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

CONSUMER := $(filter-out $(TESTS)/packages.c,$(wildcard $(TESTS)/*.c))
$(BUILD)/consumer: $(CONSUMER) $(wildcard $(TESTS)/*.h) $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" $(CONSUMER) $(BUILD)/libelisa_agent.a -lm -lpthread

# An expert library, installed in a package folder without a host language.
$(BUILD)/described.so: $(TESTS)/expert.elisa $(TESTS)/../described.elisa ../abi/manifest.elisa
	mkdir -p "$(BUILD)"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(BUILD)/described.o" "$<"
	$(CC) -shared -o "$@" "$(BUILD)/described.o" -lm

$(BUILD)/packages: $(TESTS)/packages.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm

test: library $(BUILD)/consumer $(BUILD)/packages $(BUILD)/described.so
	rm -f "$(BUILD)"/store "$(BUILD)"/store.*
	"$(BUILD)/consumer" "$(BUILD)/store"
	rm -rf "$(BUILD)/installed"
	sh $(TESTS)/package.sh "$(BUILD)/installed" "$(BUILD)/described.so"
	"$(BUILD)/packages" "$(BUILD)/installed"
	for file in "$(LIBRARY)" "$(BUILD)/consumer" "$(BUILD)/packages"; do \
		$(LINKED) "$$file" > "$(BUILD)/linked" || exit 1; \
		if grep -i 'libpython\|Python\.framework' "$(BUILD)/linked"; then echo "$$file needs Python" >&2; exit 1; fi; \
	done
