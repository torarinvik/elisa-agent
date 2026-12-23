"""Texts that a C function writes for its caller."""

module Written:
    public:
        const Success: i32 = 0
        const Small: i32 = 162

        # Tells how many bytes a text has and writes it where it fits.
        def given(text: view[u8], size: mutable view[i64], output: mutable view[u8]) -> i32 can[Abort.Panic]:
            requires size.len == 1
            size[0] <- text.len.i64()
            return Small if text.len > output.len
            for place, byte in text.enumerate() |output| -> Success:
                output[place] <- byte
