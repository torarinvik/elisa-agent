"""
Learned experts as objects of a store, and back (THEORY §36.11, §36.16, §36.34). The objects are those of the entries `nca/decoder@1`,
`composition`, `joint`, `correction`, `regional-policy`, `tree`, `regions`, `partition`, `projection`, `polynomial` and
`prototypes`, so whoever reads these entries reads what is kept here. An object names the experts that it is made of by their
references, and they are kept before it.

Manifests are taken as they are spelled, so that what a part declares keeps its spelling in the whole.
"""
include "./experts.elisa.inc"
include "../public/package_stores.elisa"
include "../public/combined_experts.elisa"

# What the store has to know of a learned expert and the expert itself does not say.
struct LearnedDeclaration:
    # The contract of an expert that gives labels, as manifests have it. Others have that of their parts.
    contract: CanonicalValue
    # What it costs besides its parts, a number.
    overhead: CanonicalValue
    # How many bytes it takes in memory without its parts.
    size: i64

effect LearnedKeeper:
    # The object of an expert of the host's, by its number in the store, or null where it has none.
    def bound(expert: ExpertNumber) -> usize?
    def declared(expert: ExpertNumber) -> LearnedDeclaration
    # The value that a key stands for.
    def spelled(key: ValueKey) -> CanonicalValue?

effect LearnedLoader:
    # The expert of the host's that an object is installed as, or null where there is none.
    def installed(object: usize) -> ExpertNumber?
    def keyed(value: CanonicalValue) -> ValueKey?

error LearnedObjectError:
    # The host has no object for this expert, or one that is no single expert.
    Part(expert: ExpertNumber)
    # The host has no expert for this object, which is none of a learned expert.
    Unknown(object: usize)
    # There is no form for an expert that is made in this way: a code as an answer, or work other than a table that stands alone.
    Formless(expert: ExpertNumber)
    # A key stands for nothing that can be kept, or a kept value has no key.
    Value
    # An object of a learned expert lacks something or holds it in another form.
    Malformed
    # A manifest says something else than follows from the experts that its object is made of.
    Declared(object: usize)
    Store(reason: PackageStoreError)
    Learned(reason: LearnedError)

module Spellings:
    public:
        def text(text: sview) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            catch CanonicalValues::text(text):
                value: value
                error _: raise LearnedObjectError.Malformed

        def real(number: f64) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            catch CanonicalValues::real(number):
                value: value
                error _: raise LearnedObjectError.Malformed

        def object(fields: view[CanonicalField]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            catch CanonicalValues::object(fields):
                value: value
                error _: raise LearnedObjectError.Malformed

        # An object with the fields of both.
        def joined(first: view[CanonicalField], second: view[CanonicalField]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            fields: mutable darray[CanonicalField] = first.clone()
            fields.extend(second)
            try object(fields[:])

        def reals(numbers: view[f64]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            items: darray[CanonicalValue] = [try real(number) for number in numbers]
            CanonicalValues::list(items[:])

        def pair(left: CanonicalValue, right: CanonicalValue) -> CanonicalValue can[Abort.Panic, Memory.Allocate]:
            both: darray[CanonicalValue] = [left, right]
            CanonicalValues::list(both[:])

        # The field of an object.
        def field(value: CanonicalValue&, name: sview) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            get CanonicalValues::field(value, name) else raise LearnedObjectError.Malformed

        # The same object with other values in some fields.
        def changed(value: CanonicalValue&, fields: view[CanonicalField]) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            all_fields: darray[CanonicalField] =
                names: darray[darray[u8]] = CanonicalValues::names(value)
                for name in names |all_fields: darray[CanonicalField] = fields.clone()| -> all_fields:
                    continue if any field in fields where field.name == name[:].sview()
                    all_fields.push(CanonicalField{name: name[:].sview(), value: (try field(value, name[:].sview()))})
            try object(all_fields[:])

        def characters(value: CanonicalValue&) -> darray[u8] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            get CanonicalValues::characters(value) else raise LearnedObjectError.Malformed

        def number(value: CanonicalValue&) -> f64 error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            get CanonicalValues::number(value) else raise LearnedObjectError.Malformed

        def numbers(value: CanonicalValue&) -> darray[f64] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            try listed(value)
            items: darray[CanonicalValue] = CanonicalValues::items(value)
            [try number(&item) for item in items]

        # A number from nought on.
        def count(value: CanonicalValue&) -> usize error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            small: i64 = get CanonicalValues::small(value) else raise LearnedObjectError.Malformed
            raise LearnedObjectError.Malformed if small < 0
            small.usize()

        def listed(value: CanonicalValue&) -> void error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            raise LearnedObjectError.Malformed if CanonicalValues::shape(value) != CanonicalShape.List

        def items(value: CanonicalValue&, name: sview) -> darray[CanonicalValue] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            held: CanonicalValue = try field(value, name)
            try listed(&held)
            CanonicalValues::items(&held)

        # The two values of a pair.
        def halves(value: CanonicalValue&) -> darray[CanonicalValue] error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            try listed(value)
            both: darray[CanonicalValue] = CanonicalValues::items(value)
            raise LearnedObjectError.Malformed if both.count != 2
            both

        # The reference of the object that is spelled so.
        def reference(value: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            digest: darray[u8] = PackageObjects::reference(value.spelling[:])
            try text(digest[:].sview())

        # `name/` and the reference of what a learned expert is made of, by which it is known.
        def identity(name: sview, value: CanonicalValue&) -> CanonicalValue error[LearnedObjectError] can[Abort.Panic, Memory.Allocate]:
            characters: darray[u8] =
                reference: darray[u8] = PackageObjects::reference(value.spelling[:])
                pieces: view[u8][3] = [name[:], "/"[:], reference[:]]
                [letter for piece in pieces[:] for letter in piece]
            try text(characters[:].sview())
