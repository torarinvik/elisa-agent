extern calloc(count: usize, size: usize) -> uintptr

# How the decoding calls refuse and answer.
module DecodingStatus:
    public:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Empty: i32 = 129

        def refused(reason: DecodingError) -> i32:
            match reason:
                DecodingError.Shape: Shape
                DecodingError.Malformed: 120
                DecodingError.Overflow: 121
                DecodingError.Marginals: 122
                DecodingError.Unavailable: 122
                DecodingError.Partition: 123
                DecodingError.Excess: 124
                DecodingError.NoMass: 125
                DecodingError.Rejected: 126
                DecodingError.Weight: 127
                DecodingError.Uncertified: 128
                DecodingError.Incomparable: 130
                DecodingError.Uncentred: 131

        # Write one number where the caller lent room for one.
        def told(value: f64, number: mutable view[f64]) -> i32 can[Abort.Panic]:
            number[0] <- value
            Success
