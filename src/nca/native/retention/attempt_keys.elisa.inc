"""
What an attempt at a contract rests on, as the bytes that a history files it under. Stores on disk hold them, so this
form, version 1, stays as it is: JSON without blanks and with its names in order, the two rates as exact hexadecimal
numbers such as `0x1.999999999999ap-5`, and what the screen may spend as an exact fraction in lowest terms, or `None`
without a screen. Needs `storage/records` and `history_entries`.
"""
include "../abi/manifest.elisa"
include "std:elisacore_fmt_float.elisa"

struct AttemptTerms:
    # Names the distribution, the loss and the family of experts that an answer holds for.
    context: sview
    contract: ManifestContract
    # The inputs that a contract marks for its slots.
    marks: darray[darray[u64]]
    # The loss rate that is accepted, and the chance that it is exceeded all the same.
    tolerance: f64
    confidence: f64
    # What the screen may spend, an exact fraction in lowest terms such as `1/40`, or nothing without a screen.
    screening: sview

module AttemptKeys:
    public:
        # Whether both rates are numbers and what the screen may spend is a fraction, all of it valid text.
        def is_sound(terms: AttemptTerms&) -> bool can[Abort.Panic]:
            terms.tolerance - terms.tolerance == 0.0 and terms.confidence - terms.confidence == 0.0 and Utf8::valid(terms.context[:]) and HistoryEntries::is_fraction(terms.screening)

        def written(terms: AttemptTerms&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            requires is_sound(terms)
            text: mutable darray[u8] = "{\"confidence\":\""[:].clone()
            text.extend(exact(f64_to_bits(terms.confidence))[:])
            text.extend("\",\"context\":"[:])
            text.extend(quoted(terms.context)[:])
            text.extend(",\"contract\":{\"inputs\":"[:])
            text.extend(listed(terms.contract.inputs[:])[:])
            text.extend(",\"output\":"[:])
            text.extend(quoted(terms.contract.output)[:])
            text.extend(",\"relevant\":["[:])
            for place, marks in terms.marks.enumerate() |text|:
                text.extend((",[" if place != 0 else "[")[:])
                for index, mark in marks.enumerate() |text|:
                    text.extend(","[:]) if index != 0
                    text.extend(HistoryEntries::digits(mark)[:])
                text.extend("]"[:])
            text.extend("],\"slots\":["[:])
            for place, slot in terms.contract.slots.enumerate() |text|:
                text.extend((",[" if place != 0 else "[")[:])
                text.extend(listed(slot.inputs[:])[:])
                text.extend(","[:])
                text.extend(quoted(slot.output)[:])
                text.extend("]"[:])
            text.extend("]},\"screening\":\""[:])
            text.extend((terms.screening if terms.screening.len != 0 else "None")[:])
            text.extend("\",\"tolerance\":\""[:])
            text.extend(exact(f64_to_bits(terms.tolerance))[:])
            text.extend("\",\"version\":1}"[:])
            text

    private:
        const FractionBits: u64 = 52
        const Bias: i64 = 1023
        const LeastPower: i64 = -1022

        # The bits of a finite number as hexadecimal digits with a power of two, which say exactly which one it is.
        def exact(bits: u64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: mutable darray[u8] = ("-0x" if (bits >> 63) != 0 else "0x")[:].clone()
            written.extend(("1." if is_normal(bits) else "0.")[:])
            written.extend(sixteenths(bits)[:])
            written.extend(("p-" if power(bits) < 0 else "p+")[:])
            written.extend(HistoryEntries::digits((-power(bits) if power(bits) < 0 else power(bits)).u64())[:])
            written

        def is_normal(bits: u64) -> bool:
            ((bits >> FractionBits) & 2047) != 0

        def power(bits: u64) -> i64:
            return ((bits >> FractionBits) & 2047).i64() - Bias if is_normal(bits)
            LeastPower if (bits << 1) != 0 else 0

        # The digits behind the point.
        def sixteenths(bits: u64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            [RecordCodec::hex_digit(((bits >> (48 - 4 * place).u64()) & 15).u8()) for place in 0..<13]

        def listed(texts: view[sview]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: mutable darray[u8] = "["[:].clone()
            for place, name in texts.enumerate() |written|:
                written.extend(","[:]) if place != 0
                written.extend(quoted(name)[:])
            written.extend("]"[:])
            written

        def quoted(name: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: mutable darray[u8] = "\""[:].clone()
            for byte in name[:] |written|:
                written <-
                    letter: u8 = RecordCodec::escape(byte)
                    if letter != 0:
                        written.push(92).push(letter)
                    elif byte < 32:
                        written.push(92).push('u').push('0').push('0').push(RecordCodec::hex_digit(byte >> 4)).push(RecordCodec::hex_digit(byte & 15))
                    else:
                        written.push(byte)
            written.extend("\""[:])
            written
