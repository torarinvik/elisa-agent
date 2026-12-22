# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler
# and make, and no Python: make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 BUILD=/tmp/elisa-agent
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi
SOURCES := elisa_agent.elisa $(wildcard ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa)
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

test: library $(BUILD)/consumer
	rm -f "$(BUILD)"/store "$(BUILD)"/store.*
	"$(BUILD)/consumer" "$(BUILD)/store"
	for file in "$(LIBRARY)" "$(BUILD)/consumer"; do \
		$(LINKED) "$$file" > "$(BUILD)/linked" || exit 1; \
		if grep -i 'libpython\|Python\.framework' "$(BUILD)/linked"; then echo "$$file needs Python" >&2; exit 1; fi; \
	done
