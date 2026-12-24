"""
Keys for experts, and chances by how nearly they point the way the description of a situation does (THEORY §83.1). An
expert has a number and may have several keys.
"""
include "estimation/similarity.elisa"
include "estimation/softmax.elisa"

struct KeyBook:
    # exp(sharpness (cos - 1)) is a key's weight.
    sharpness: f64
    # How wide each key is, or nought before the first.
    width: mutable usize
    values: mutable darray[f64]
    norms: mutable darray[f64]
    # The expert that has each key.
    owners: mutable darray[i64]

module KeyBooks:
    private:
        def finite(values: view[f64]) -> bool:
            not (any value in values where value - value != 0.0)

        def key[@r](book: KeyBook& @r, place: usize) -> view[f64] @r can[Abort.Panic]:
            book.values[place * book.width:(place + 1) * book.width]

        # The place of each expert with keys among these, or -1.
        def places_of(book: KeyBook&, experts: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            highest: i64 = (owner if owner > most else most for owner in book.owners with most: i64 = -1)
            for place, expert in experts.enumerate() |places: darray[i64] = [-1 for _ in 0..<(highest + 1)]| -> places:
                if expert >= 0 and expert <= highest:
                    places[expert] <- place.i64()

        # exp(sharpness (cos - 1)) for each of these experts, summed over its keys.
        def weighed(book: KeyBook&, experts: view[i64], places: view[i64], description: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            cosines: darray[f64] =
                length: f64 = Similarity::norm_hint(description)
                [Similarity::cosine(key(book, row), description, book.norms[row], length) if places[owner] >= 0 else -1.0 for row, owner in book.owners.enumerate()]
            # exp(-700) is still normal; above that sharpness the best score is what the others are measured from.
            shift: f64 = 1.0 if book.sharpness <= 350.0 else (cosine if cosine > best else best for cosine in cosines with best: f64 = -1.0)
            for row, owner in book.owners.enumerate() |weights: darray[f64] = [Softmax::weight(-1.0, shift, book.sharpness) if expert < 0 else 0.0 for expert in experts]| -> weights:
                if places[owner] >= 0:
                    weights[places[owner]] <- weights[places[owner]] + Softmax::weight(cosines[row], shift, book.sharpness)

    public:
        def empty(sharpness: f64) -> KeyBook can[Memory.Allocate]:
            requires sharpness > 0.0
            KeyBook{sharpness: sharpness, width: 0, values: [], norms: [], owners: []}

        # Whether numbers may be a key or a description here.
        def fits(book: KeyBook&, values: view[f64]) -> bool:
            values.len > 0 and (book.width == 0 or values.len == book.width) and finite(values)

        def added(book: mutable KeyBook&, owner: i64, values: view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            requires owner >= 0 and fits(book, values)
            book.width <- values.len
            book.norms.push(Similarity::norm_hint(values))
            book.owners.push(owner)
            for value in values |book|:
                book.values.push(value)

        # A chance for each of so many experts by the order they come in: a half, a sixth, a twelfth and so on.
        def by_order(count: usize) -> darray[f64] can[Memory.Allocate]:
            [1.0 / ((place + 1) * (place + 2)).f64() for place in 0..<count]

        # The chance of each of so many experts of which none has a key.
        def alike(count: usize) -> darray[f64] can[Memory.Allocate]:
            [1.0 / count.f64() for _ in 0..<count]

        # A chance for each of these experts, at most one together. -1 stands for an expert without a key, which has the
        # chance of one whose key points the other way.
        def chances(book: KeyBook&, experts: view[i64], description: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            requires fits(book, description)
            weights: darray[f64] =
                places: darray[i64] = places_of(book, experts)
                return alike(experts.len) if not (any owner in book.owners where places[owner] >= 0)
                weighed(book, experts, places[:], description)
            whole: f64 = (sum + weight for weight in weights with sum: f64 = 0.0)
            [weight / whole for weight in weights] if whole > 0.0 else weights
