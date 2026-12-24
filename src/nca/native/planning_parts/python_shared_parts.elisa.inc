# What parts are worth sharing, as Python calls it: uses as two columns, and numbers written where the caller says.
include "../public/planning/shared_parts.elisa"

# Writes the size of the experts and the length of the route.
def parts_balanced(content: f64, address: f64, numbers: mutable view[f64]) -> void error[SharingError] can[Abort.Panic]:
    raise SharingError.Range if numbers.len != 2
    found: BalancedSize = try SharedParts::balanced(content, address)
    numbers[0] <- found.size
    numbers[1] <- found.route

# The place of the expert that holds each part, or -1 for a part left to its users and -2 for one that nobody uses. Writes the
# address, the cost and the cost with every part apart.
def parts_gathered(parts: view[i64], users: view[i64], lengths: view[f64], numbers: mutable view[f64]) -> darray[i64] error[SharingError] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
    raise SharingError.Range if numbers.len != 3
    raise SharingError.Part if parts.len != users.len
    library: SharedLibrary =
        uses: darray[PartUse] = [PartUse{part: part, user: users[place]} for place, part in parts.enumerate()]
        try SharedParts::gathered(uses[:], lengths)
    numbers[0] <- library.address
    numbers[1] <- library.cost
    numbers[2] <- library.apart
    places: mutable darray[i64] = [-2 for _ in lengths]
    _ = |places|
        for part in library.private_parts |places|:
            places[part] <- -1
        for place, expert in library.experts.enumerate() |places|:
            for part in expert.parts |places|:
                places[part] <- place.i64()
    places
