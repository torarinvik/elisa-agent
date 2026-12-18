include "../abi/numeric_wire.elisa"

# Materialize complete, strided byte rows in reusable numerical storage.
def read_f64_observations(storage: view[u8], lengths: view[i64], stride: i64, width: i64, output: mutable view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
    raise EpisodeError.InvalidContract if:
        width < 1 or stride < 8 or width > stride / 8
        output.len % width.usize() != 0 or output.len / width.usize() != lengths.len
        lengths.len > storage.len / stride.usize()
    raise EpisodeError.InvalidObservation if any length in lengths where length != width * 8
    for row in 0..<lengths.len |output|:
        for column in 0..<width |output|:
            value: f64 =
                field: view[u8] =
                    first: usize = row * stride.usize() + column.usize() * 8
                    storage[first:first + 8]
                assert(field.len == 8)
                Binary64::little_endian(field) can Abort.Panic
            raise EpisodeError.InvalidObservation if value - value != 0.0
            output[row * width.usize() + column.usize()] <- value
