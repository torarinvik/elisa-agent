module Monomials:
    public:
        def valid(offsets: view[i64], indices: view[i64], width: usize) -> bool can[Abort.Panic]:
            return false if offsets.len == 0 or offsets[0] != 0 or offsets[offsets.len - 1] != indices.len.i64()
            return false if any index in indices where index < 0 or index.usize() >= width
            all term in 0..<offsets.len - 1 where offsets[term] <= offsets[term + 1]

        def product(values: view[f64], indices: view[i64], begin: usize, end: usize) -> f64 can[Abort.Panic]:
            for index in indices[begin:end] |value: f64 = 1.0| -> value:
                value <- value * values[index.usize()]
