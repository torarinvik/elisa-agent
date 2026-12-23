"""
The probes that a few values place in any scene, and the turns that carry such a pool onto itself (THEORY §54.6, §54.8).

A probe is a row as `AnchoredScenes` reads it. A turn sends each axis to an axis, forwards or backwards: an offset goes to
the turned offset, and a bearing to the bearing along the turned axis, from the other value where the axis is reversed.
Fixed positions stay.
"""
include "./anchored_scenes.elisa.inc"

error PoolError:
    # A row is no probe, or a number is out of range.
    Shape
    # There are more than `MostAxes` axes, or the answer has more than `MostNumbers` numbers.
    TooLarge

module AnchorPools:
    public:
        # A scene of d axes has 2^d * d! turns: 46,080 for 6 axes, and 645,120 for 7.
        const MostAxes: usize = 6
        const MostNumbers: usize = 134217728

        # Every offset within `reach` of each of `kinds` values but the value's own place, and then for every value and
        # every other the way from the first to the second along each axis.
        def pool(kinds: usize, reach: i64, axes: usize) -> darray[i64] error[PoolError] can[Memory.Allocate, Abort.Panic]:
            raise PoolError.Shape if reach < 0
            offsets: usize = try offset_count(reach, axes)
            raise PoolError.TooLarge if not fits(kinds, offsets, axes)
            for value in 0..<kinds |rows: darray[i64] = []| -> joined(rows, bearings(kinds, axes)):
                for number in 0..<offsets |rows|:
                    continue if number == offsets / 2
                    rows.extend([SceneProbes::Beside, value.i64(), 0, 0])
                    rows.extend(offset_at(number, reach, axes))

        # How many ways there are to turn a scene.
        def turn_count(axes: usize) -> usize:
            requires axes <= MostAxes
            factorial(axes) << axes

        # For every turn that carries each probe to one of the pool, the place of the probe that stands in each one's
        # place, a row for a turn. The turns that leave every probe in place come first.
        def turns(rows: view[i64], axes: usize) -> darray[i64] error[PoolError] can[Memory.Allocate, Abort.Panic]:
            raise PoolError.TooLarge if axes > MostAxes
            held: PooledProbes = try pooled(rows, axes)
            count: usize = rows.len / (SceneProbes::Head + axes)
            orders: usize = factorial(axes)
            for number in 0..<orders |still: darray[i64] = [], moved: darray[i64] = []| -> joined(still, moved):
                order: darray[usize] = order_at(number, axes)
                for signs in 0..<(1.usize() << axes) |still, moved|:
                    places: darray[i64] = get carried(held, rows, order[:], signs) else continue
                    raise PoolError.TooLarge if still.count + moved.count + count > MostNumbers
                    if all place in 0..<count where places[place] == place.i64():
                        still.extend(places)
                    else:
                        moved.extend(places)

    private:
        # The probes by number, and the last place at which each stands.
        struct PooledProbes:
            numbers: WordTable
            places: darray[i64]

        def pooled(rows: view[i64], axes: usize) -> PooledProbes error[PoolError] can[Memory.Allocate, Abort.Panic]:
            width: usize = SceneProbes::Head + axes
            raise PoolError.Shape if rows.len % width != 0 or any row in 0..<rows.len / width where not turnable(rows[row * width:(row + 1) * width], axes)
            for row in 0..<rows.len / width |numbers: WordTable = WordTables::empty(), places: darray[i64] = []| -> PooledProbes{numbers: numbers, places: places}:
                number: usize = WordTables::intern(&numbers, rows[row * width:(row + 1) * width]).usize()
                places.push(row.i64()) if number == places.count
                places[number] <- row.i64()

        def factorial(number: usize) -> usize:
            requires number <= MostAxes
            (product * factor for factor in 1..<number + 1 with product: usize = 1)

        def joined(first: darray[i64], second: darray[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [...first, ...second]

        # Whether the rows of a pool have few enough numbers.
        def fits(kinds: usize, offsets: usize, axes: usize) -> bool:
            return true if kinds == 0
            return false if kinds > MostNumbers or axes > MostNumbers / kinds
            offsets + kinds * axes <= MostNumbers / (SceneProbes::Head + axes) / kinds

        def offset_count(reach: i64, axes: usize) -> usize error[PoolError]:
            raise PoolError.TooLarge if reach > MostNumbers.i64()
            side: usize = 2 * reach.usize() + 1
            for _ in 0..<axes |count: usize = 1| -> count:
                break if side == 1
                raise PoolError.TooLarge if count > MostNumbers / side
                count <- count * side

        # Offsets in rising order, the last axis fastest.
        def offset_at(number: usize, reach: i64, axes: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for axis in 0..<axes |offset: darray[i64] = [0 for _ in 0..<axes], left: usize = number| -> offset:
                side: usize = 2 * reach.usize() + 1
                offset[axes - 1 - axis] <- (left % side).i64() - reach
                left <- left / side

        def bearings(kinds: usize, axes: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for origin in 0..<kinds |rows: darray[i64] = []| -> rows:
                for goal in 0..<kinds |rows|:
                    continue if goal == origin
                    for axis in 0..<axes |rows|:
                        rows.extend([SceneProbes::Toward, origin.i64(), goal.i64(), axis.i64()])
                        rows.extend([0 for _ in 0..<axes])

        def turnable(row: view[i64], axes: usize) -> bool can[Abort.Panic]:
            AnchoredScenes::is_probe(row, axes) and all step in row[SceneProbes::Head:] where step > -9223372036854775807 - 1

        # The orders of the axes, rising as words are: the axis that each axis goes to.
        def order_at(number: usize, axes: usize) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            for axis in 0..<axes |order: darray[usize] = [], free: darray[usize] = [axis for axis in 0..<axes], left: usize = number| -> order:
                chosen: usize = free[left / factorial(axes - 1 - axis)]
                left <- left % factorial(axes - 1 - axis)
                free <- [other for other in free if other != chosen]
                order.push(chosen)

        # Whether the turn numbered `signs` reverses an axis. The first axis changes last.
        def reversed(signs: usize, axis: usize, axes: usize) -> bool:
            requires axis < axes
            (signs >> (axes - 1 - axis)) & 1 == 1

        # Where a turn carries each probe, or null where it carries one out of the pool.
        def carried(held: PooledProbes&, rows: view[i64], order: view[usize], signs: usize) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            width: usize = SceneProbes::Head + order.len
            for row in 0..<rows.len / width |places: darray[i64] = []| -> places:
                number: i64 =
                    probe: darray[i64] = turned(rows[row * width:(row + 1) * width], order, signs)
                    WordTables::find(held.numbers, probe[:])
                return null if number < 0
                places.push(held.places[number.usize()])

        def turned(row: view[i64], order: view[usize], signs: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if row[0] == SceneProbes::Beside:
                for axis, step in row[SceneProbes::Head:].enumerate() |probe: darray[i64] = row.clone()| -> probe:
                    probe[SceneProbes::Head + order[axis]] <- -step if reversed(signs, axis, order.len) else step
            elif row[0] == SceneProbes::Toward:
                first, second = ((row[2], row[1]) if reversed(signs, row[3].usize(), order.len) else (row[1], row[2]))
                [SceneProbes::Toward, first, second, order[row[3].usize()].i64(), ...row[SceneProbes::Head:]]
            else:
                row.clone()
