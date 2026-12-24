# Builds the program that `python -m nca.native` runs, beside the sources that it builds. Needs only make and an Elisa compiler:
#   make -C src/nca/native/building ELISAC=path/to/elisac-stage1
# The Makefile of the C library includes this one, from a folder beside it.
ELISAC ?= $(or $(ELISA_STAGE1),elisac-stage1)

.PHONY: builder
builder: ../elisa-agent-build
../elisa-agent-build: ../building/elisa_build.elisa $(foreach folder,building homes packages libraries,$(wildcard ../$(folder)/*.elisa.inc)) $(wildcard ../abi/*.elisa)
	"$(ELISAC)" -Wnever-leak=strict -fstrict-fp -O2 -I ../abi -I ../public -emit exe -o "$@.new" "$<"
	mv "$@.new" "$@"
