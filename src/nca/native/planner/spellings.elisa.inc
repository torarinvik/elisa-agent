"""
The types that requests spell. A host asks for the same few types again and again, so each text is read once.
"""
include "../caching/named_places.elisa.inc"
include "./types.elisa.inc"

struct SpelledTypes:
    texts: mutable NamedPlaces
    # The type that each text spells, by the text's place.
    terms: mutable darray[i64]

module Spellings:
    private:
        def read(types: mutable TypeTable&, text: view[u8]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            term, open = |types|
                names: darray[i64] = TypeTerms::variables_in(types, text)
                found: TypeTerms::ReadTerm = try TypeTerms::read(types, text, 0, names[:])
                raise PlannerError.Malformed if found.next != text.len
                (found.term, names.count > 0)
            raise PlannerError.Open if open
            term

    public:
        def none() -> SpelledTypes can[Memory.Allocate]:
            SpelledTypes{texts: Places::none(), terms: []}

        # The type of a text that was read before, or null.
        def known(spelled: SpelledTypes&, text: view[u8]) -> i64? can[Abort.Panic]:
            place: i64 = Places::of(&spelled.texts, text)
            spelled.terms[place] if place >= 0 else null

        # The type that a text spells, which may have no variable.
        def of(spelled: mutable SpelledTypes&, types: mutable TypeTable&, text: view[u8]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            known: i64 = Places::of(&spelled.texts, text)
            if known >= 0:
                spelled.terms[known]
            else:
                term: i64 = try read(types, text)
                _ = Places::entered(&spelled.texts, text) can Global{Read,Write}
                spelled.terms.push(term)
                term
