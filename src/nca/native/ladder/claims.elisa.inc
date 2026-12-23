"""
The temperatures of a rung as a calibration claims them (THEORY §28.4), in canonical JSON: `{"temperatures":[...]}` with
a pair for each decision and its temperature. A decision is `null` for the whole output and else the list of its entries,
where an entry of one class is that class and any other the list of its classes. A reader takes the pairs in any order.
"""
include "./rungs.elisa.inc"
include "../packages/canonical.elisa.inc"

module RungClaims:
    public:
        def written(rung: RungState&) -> darray[u8] error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Temperature if any temperature in rung.temperatures where not positive(temperature)
            text: mutable darray[u8] = "{\"temperatures\":["[:].clone()
            for place, number in Rungs::in_order(rung).enumerate() |text|:
                text.extend((",[" if place != 0 else "[")[:])
                text.extend(entries(Rungs::asked(rung, number))[:])
                text.extend(","[:])
                text.extend(CanonicalJson::shortest(rung.temperatures[number])[:])
                text.extend("]"[:])
            text.extend("]}"[:])
            text

        # A rung without observations that knows what a claim states.
        def read(claim: view[u8]) -> RungState error[RungError] can[Memory.Allocate, Abort.Panic]:
            catch CanonicalJson::read(claim):
                document: try stated(&document)
                error _: raise RungError.Shape

    private:
        # Whole numbers from here on are not all told apart by a double.
        const Uncounted: f64 = 9007199254740992.0

        struct ClaimedDecision:
            classes: darray[i64]
            sizes: darray[i64]

        def positive(temperature: f64) -> bool:
            temperature > 0.0 and temperature - temperature == 0.0

        def entries(decision: AskedDecision) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            return "null"[:].clone() if AskedDecisions::whole(decision)
            text: mutable darray[u8] = "["[:].clone()
            for entry, size in decision.sizes.enumerate() |text, first: usize = 0|:
                text.extend(","[:]) if entry != 0
                text.extend("["[:]) if size != 1
                for place, class in decision.classes[first:first + size.usize()].enumerate() |text|:
                    text.extend(","[:]) if place != 0
                    text.extend(CanonicalJson::whole_digits(class.u64())[:])
                text.extend("]"[:]) if size != 1
                first <- first + size.usize()
            text.extend("]"[:])
            text

        def stated(document: JsonDocument&) -> RungState error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if document.nodes[0].shape != JsonShape.Object
            list: usize = get CanonicalJson::member(document, 0, "temperatures") else raise RungError.Shape
            for pair in try items(document, list) |state: RungState = Rungs::empty()| -> state:
                parts: darray[usize] = try items(document, pair)
                raise RungError.Shape if parts.count != 2 or not numeric(document, parts[1])
                raise RungError.Temperature if not positive(CanonicalJson::number(document, parts[1]))
                decision: ClaimedDecision = try decided(document, parts[0])
                Rungs::stated(&state, AskedDecision{classes: decision.classes[:], sizes: decision.sizes[:]}, CanonicalJson::number(document, parts[1]))

        def items(document: JsonDocument&, place: usize) -> darray[usize] error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if document.nodes[place].shape != JsonShape.List
            CanonicalJson::held(document, place)

        def numeric(document: JsonDocument&, place: usize) -> bool can[Abort.Panic]:
            document.nodes[place].shape == JsonShape.Whole or document.nodes[place].shape == JsonShape.Real

        def decided(document: JsonDocument&, place: usize) -> ClaimedDecision error[RungError] can[Memory.Allocate, Abort.Panic]:
            return ClaimedDecision{classes: [], sizes: []} if document.nodes[place].shape == JsonShape.Null
            decision: ClaimedDecision =
                for entry in try items(document, place) |classes: darray[i64] = [], sizes: darray[i64] = []| -> ClaimedDecision{classes: classes, sizes: sizes}:
                    listed: darray[usize] = [entry] if document.nodes[entry].shape == JsonShape.Whole else try items(document, entry)
                    for class in listed |classes|:
                        classes.push(try class_at(document, class))
                    sizes.push(listed.count.i64())
            raise RungError.Partition if decision.sizes.count == 0 or not AskedDecisions::is_partition(AskedDecision{classes: decision.classes[:], sizes: decision.sizes[:]})
            decision

        def class_at(document: JsonDocument&, place: usize) -> i64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if document.nodes[place].shape != JsonShape.Whole
            number: f64 = CanonicalJson::number(document, place)
            raise RungError.Partition if number < 0.0
            raise RungError.Column if number >= Uncounted
            number.i64()
