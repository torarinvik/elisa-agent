"""
Numbers of any size as C and Python hand them over: from nought on, in base 256, the lowest digit first.
"""
include "std:elisacore_bigint.elisa"

module WideNumbers:
    public:
        def digits(number: BigInt) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            signed: darray[u8] = number.bytes()
            # The byte that only says that the number is not negative goes.
            signed[0:signed.count - (1 if signed.count > 1 and signed[signed.count - 1] == 0 else 0)].clone()

        def read(digits: view[u8]) -> BigInt can[Memory.Allocate, Abort.Panic]:
            signed: mutable darray[u8] = digits.clone()
            signed <- signed.push(0)
            get BigInt::from_bytes(signed[:]) else BigInt(0)
