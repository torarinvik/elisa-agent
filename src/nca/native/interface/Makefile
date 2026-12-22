# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler, make
# and Elisa Learn's `src` folder, whose probability bounds are compiled in, and no Python:
#   make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 ELISA_LEARN_SOURCES=path/to/src BUILD=/tmp/elisa-agent
# The test also builds an expert library, which needs ELISA_RUNTIME_OBJ=path/to/elisacore_runtime.o.
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
$(if $(ELISA_LEARN_SOURCES),,$(error set ELISA_LEARN_SOURCES to the src folder of Elisa Learn))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I "$(ELISA_LEARN_SOURCES)"
SOURCES := elisa_agent.elisa $(wildcard ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa ../evidence/*.elisa.inc ../learning/*.elisa.inc *.elisa.inc ../live/*.elisa.inc ../libraries/*.elisa.inc)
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

$(BUILD)/consumer: $(TESTS)/consumer.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm -lpthread

$(BUILD)/experts/summing.so: ../../../../tests/native/live/summing.elisa $(wildcard ../abi/*.elisa)
	mkdir -p "$(BUILD)/experts"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(BUILD)/summing.o" "$<"
	$(CC) -shared -o "$@" "$(BUILD)/summing.o" "$(ELISA_RUNTIME_OBJ)" -lm

$(BUILD)/agent: $(TESTS)/agent.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm -lpthread

test: library $(BUILD)/consumer $(BUILD)/agent $(BUILD)/experts/summing.so
	rm -f "$(BUILD)"/store "$(BUILD)"/store.*
	"$(BUILD)/consumer" "$(BUILD)/store"
	"$(BUILD)/agent" "$(BUILD)/experts" "$(BUILD)/store.agent"
	for file in "$(LIBRARY)" "$(BUILD)/consumer" "$(BUILD)/agent"; do \
		$(LINKED) "$$file" > "$(BUILD)/linked" || exit 1; \
		if grep -i 'libpython\|Python\.framework' "$(BUILD)/linked"; then echo "$$file needs Python" >&2; exit 1; fi; \
	done
