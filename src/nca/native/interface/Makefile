# Builds the agent core's C library, its header and a test of both. Needs an Elisa compiler, a C compiler, make
# and Elisa Learn's `src` folder, whose probability bounds are compiled in, and no Python:
#   make -C src/nca/native/interface test ELISAC=path/to/elisac-stage1 ELISA_LEARN_SOURCES=path/to/src BUILD=/tmp/elisa-agent
ELISAC ?= elisac-stage1
$(if $(BUILD),,$(error set BUILD to a folder outside the source tree))
$(if $(ELISA_LEARN_SOURCES),,$(error set ELISA_LEARN_SOURCES to the src folder of Elisa Learn))
TESTS := ../../../../tests/interface/library
FLAGS := -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I "$(ELISA_LEARN_SOURCES)"
SOURCES := elisa_agent.elisa $(wildcard ../storage/*.elisa.inc ../*.elisa.inc ../abi/*.elisa ../evidence/*.elisa.inc ../learning/*.elisa.inc ../retention/*.elisa.inc *.elisa.inc)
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

# The expert libraries and the world the tests ask.
$(BUILD)/experts/%.so: ../../../../tests/learning/inquiry/%.elisa
	mkdir -p "$(BUILD)/experts"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(BUILD)/experts/$*.o" "$<"
	$(CC) -shared -o "$@" "$(BUILD)/experts/$*.o"

$(BUILD)/experts/%.so: ../../../../tests/native/%.elisa
	mkdir -p "$(BUILD)/experts"
	ELISA_STAGE1_PIC=1 "$(ELISAC)" $(FLAGS) -emit obj -o "$(BUILD)/experts/$*.o" "$<"
	$(CC) -shared -o "$@" "$(BUILD)/experts/$*.o"

$(BUILD)/learner: $(TESTS)/learner.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h $(addprefix $(BUILD)/experts/,expert.so hesitant.so learner.so)
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm

$(BUILD)/inquiry: $(TESTS)/inquiry.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h $(BUILD)/experts/inquiry_world.so
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm

$(BUILD)/programs: $(TESTS)/programs.c $(BUILD)/libelisa_agent.a $(BUILD)/elisa_agent.h $(BUILD)/experts/ports.so
	$(CC) -Wall -Wextra -Werror -O2 -I"$(BUILD)" -o "$@" "$<" $(BUILD)/libelisa_agent.a -lm

test: library $(BUILD)/consumer $(BUILD)/learner $(BUILD)/inquiry $(BUILD)/programs
	"$(BUILD)/programs" "$(BUILD)/experts/ports.so"
	"$(BUILD)/inquiry" "$(BUILD)/experts/inquiry_world.so"
	rm -f "$(BUILD)"/experts/store "$(BUILD)"/experts/store.*
	"$(BUILD)/learner" "$(BUILD)/experts"
	rm -f "$(BUILD)"/store "$(BUILD)"/store.*
	"$(BUILD)/consumer" "$(BUILD)/store"
	for file in "$(LIBRARY)" "$(BUILD)/consumer"; do \
		$(LINKED) "$$file" > "$(BUILD)/linked" || exit 1; \
		if grep -i 'libpython\|Python\.framework' "$(BUILD)/linked"; then echo "$$file needs Python" >&2; exit 1; fi; \
	done
