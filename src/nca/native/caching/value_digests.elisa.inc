"""
Spelling values by their content, so that they can be told apart by a hash (THEORY §28.5). A value is a row of parts, each
with a letter for its kind and its length or an end, so that no two values are spelled alike. A list says how many values
follow it, and a record how many keys and values, sorted by key.
"""
include "std:elisacore_fmt_float.elisa"

module ValueSpelling:
    private:
        const Fraction: u64 = 0xfffffffffffff

        def decimal(output: mutable darray[u8]&, value: u64) -> void can[Memory.Allocate, Abort.Panic]:
            decimal(output, value / 10) if value >= 10
            output.push(48 + (value % 10).u8())

        # The 13 hexadecimal digits of a fraction.
        def fraction(output: mutable darray[u8]&, bits: u64) -> void can[Memory.Allocate]:
            for place in 0..<13 |output|:
                digit: u8 = ((bits >> (48 - 4 * place.u64())) & 15).u8()
                output.push(48 + digit if digit < 10 else 87 + digit)

        def exponent(output: mutable darray[u8]&, value: i64) -> void can[Memory.Allocate, Abort.Panic]:
            output.extend("p-"[:] if value < 0 else "p+"[:])
            decimal(output, (-value if value < 0 else value).u64())

        def magnitude(output: mutable darray[u8]&, bits: u64) -> void can[Memory.Allocate, Abort.Panic]:
            power: i64 = ((bits >> 52) & 2047).i64()
            if bits & 0x7fffffffffffffff == 0:
                output.extend("0x0.0p+0"[:])
            elif power == 2047:
                output.extend("inf"[:])
            else:
                output.extend("0x0."[:] if power == 0 else "0x1."[:])
                fraction(output, bits & Fraction)
                exponent(output, -1022 if power == 0 else power - 1023)

    public:
        def nothing(output: mutable darray[u8]&) -> void can[Memory.Allocate]:
            output.push(110)

        def truth(output: mutable darray[u8]&, value: bool) -> void can[Memory.Allocate]:
            output.push(84 if value else 70)

        # An integer of any size, by its decimal digits.
        def integer(output: mutable darray[u8]&, digits: view[u8]) -> void can[Memory.Allocate]:
            output.push(105)
            output.extend(digits)
            output.push(59)

        # A number by its exact bits. What is not a number has no spelling, and answers false.
        def real(output: mutable darray[u8]&, value: f64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if value != value
            output.push(102)
            output.push(45) if f64_to_bits(value) >> 63 != 0
            magnitude(output, f64_to_bits(value))
            output.push(59)
            true

        def text(output: mutable darray[u8]&, value: view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            output.push(115)
            decimal(output, value.len.u64())
            output.push(58)
            output.extend(value)

        # Before the values of a list.
        def list(output: mutable darray[u8]&, count: usize) -> void can[Memory.Allocate, Abort.Panic]:
            output.push(108)
            decimal(output, count.u64())
            output.push(58)

        # Before the keys, each a text, and the values of a record.
        def record(output: mutable darray[u8]&, count: usize) -> void can[Memory.Allocate, Abort.Panic]:
            output.push(100)
            decimal(output, count.u64())
            output.push(58)

        # Before the value of an alternative, by the digits of its index.
        def alternative(output: mutable darray[u8]&, digits: view[u8]) -> void can[Memory.Allocate]:
            output.push(99)
            output.extend(digits)
            output.push(58)

        # An array: what it is and its bytes.
        def block(output: mutable darray[u8]&, kind: view[u8], content: view[u8]) -> void can[Memory.Allocate]:
            output.push(97)
            output.extend(kind)
            output.push(58)
            output.extend(content)
