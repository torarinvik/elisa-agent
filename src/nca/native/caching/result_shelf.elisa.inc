"""
The bytes of results that are kept, by the places that `ResultKeeping` gives out. They stand one after another. Once most of the
room holds what was given up, the rest moves together, so that the room stays within a few times the bytes that are kept.
"""
struct ShelvedResult:
    first: i64
    stop: i64
    # How sure the expert was.
    confidence: f64

struct ResultShelf:
    bytes: mutable darray[u8]
    # At a place where nothing is kept, a result without bytes.
    results: mutable darray[ShelvedResult]
    # How many bytes the results take that are kept.
    kept: mutable i64

module ResultShelves:
    private:
        # Room for what was given up that is not worth moving anything for.
        const Slack: i64 = 65536
        const Nothing: ShelvedResult = ShelvedResult{first: 0, stop: 0, confidence: 0.0}

        def size(result: ShelvedResult) -> i64:
            result.stop - result.first

        # Moves the results together where more than half of the room holds nothing.
        def tidied(shelf: mutable ResultShelf&) -> void can[Memory.Allocate, Abort.Panic]:
            return if shelf.bytes.count.i64() <= 2 * shelf.kept + Slack
            _ = |shelf|
                together: darray[u8] =
                    for place, result in shelf.results.clone().enumerate() |shelf, together: darray[u8] = []| -> together:
                        first: i64 = together.count.i64()
                        together.extend(shelf.bytes[result.first:result.stop])
                        shelf.results[place] <- ShelvedResult{first: first, stop: together.count.i64(), confidence: result.confidence}
                shelf.bytes[0:together.count] <- together
                shelf.bytes.resize(together.count)

    public:
        def empty() -> ResultShelf can[Memory.Allocate]:
            ResultShelf{bytes: [], results: [], kept: 0}

        # Keeps a result at a place where nothing is.
        def put(shelf: mutable ResultShelf&, place: i64, bytes: view[u8], confidence: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires place >= 0
            while shelf.results.count.i64() <= place |shelf|:
                shelf.results.push(Nothing)
            tidied(shelf)
            first: i64 = shelf.bytes.count.i64()
            shelf.bytes.extend(bytes)
            shelf.results[place] <- ShelvedResult{first: first, stop: first + bytes.len.i64(), confidence: confidence}
            shelf.kept <- shelf.kept + bytes.len.i64()

        def left(shelf: mutable ResultShelf&, place: i64) -> void can[Abort.Panic]:
            shelf.kept <- shelf.kept - size(shelf.results[place])
            shelf.results[place] <- Nothing

        def bytes[@storage](shelf: ResultShelf& @storage, place: i64) -> view[u8] @storage can[Abort.Panic]:
            shelf.bytes[shelf.results[place].first:shelf.results[place].stop]

        def confidence(shelf: ResultShelf&, place: i64) -> f64 can[Abort.Panic]:
            shelf.results[place].confidence
