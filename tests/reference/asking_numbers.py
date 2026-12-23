"""The numbers of recorded askings as they were worked out in Python, to compare the ``asking`` kernel with.

Its functions take what the kernel's take: flat tables, with places, options and ways as numbers in the order they
were first recorded. An option is one asking at one place, and a way is an option with a place it led to. The
worths agree with the kernel's but for rounding, since NumPy adds in another order (§76.13 to §76.23)."""
from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Iterator, Mapping, Sequence
from typing import Any

import numpy as np

WITHIN = 1e-9
"""How far two amounts may lie apart and count as the same where a record is valued."""
GRID = np.geomspace(1.0, 2.0, 41)
"""The powers tried where one is learned."""


class TrustError(ValueError):
    """Scores that are not finite have no chances."""


Tables = Mapping[str, Any]
Numbers = Sequence[float] | np.ndarray


def _band(chance: float, bands: int) -> int:
    return min(int(chance * bands), bands - 1)


def asking_note(table: array[float] | np.ndarray, bands: int, before: Numbers, after: Numbers) -> None:
    for first, then in zip(before, after, strict=True):
        table[_band(first, bands) * bands + _band(then, bands)] += 1.0


def asking_judge(table: array[float] | np.ndarray, bands: int, chance: float, paid: float) -> None:
    band = _band(chance, bands)
    table[2 * band] += 1.0
    table[2 * band + 1] += paid


def _tables(record: Tables) -> np.ndarray:
    return np.array(record["counts"], dtype=np.float64).reshape(-1, record["bands"], record["bands"])


def asking_times(record: Tables, option: int, chance: float) -> float:
    band, tables = _band(chance, record["bands"]), _tables(record)
    return float(sum(tables[way, band].sum() for way, taken in enumerate(record["ways"][::2]) if taken == option))


def asking_visits(record: Tables, place: int, chance: float) -> float:
    given = float(record["answers"][2 * (place * record["bands"] + _band(chance, record["bands"]))])
    return given + sum(asking_times(record, option, chance) for option, at in enumerate(record["options"]) if at == place)


def asking_value(record: Tables, charges: Numbers, prices: Numbers, middles: np.ndarray, pull: float, sweeps: int,
                 cells: np.ndarray) -> None:
    bands, places, tables = record["bands"], record["places"], _tables(record)
    answers = np.array(record["answers"], dtype=np.float64).reshape(places, bands, 2)
    leaves = np.array([(table[:, 1] + pull * middles) / (table[:, 0] + pull) if table[:, 0].any() else middles
                       for table in answers]).reshape(places, bands)
    ways: dict[int, dict[int, tuple[np.ndarray, list[tuple[int, np.ndarray]]]]] = {}
    for option, place in enumerate(record["options"]):
        ways.setdefault(place, {})[option] = (np.zeros(bands), [])
    for way, option in enumerate(record["ways"][::2]):
        ways[record["options"][option]][option][1].append((record["ways"][2 * way + 1], tables[way]))
    for asked in ways.values():  # the counts of each option as the shares of where it led
        for option, (seen, later) in asked.items():
            seen += sum(table.sum(1) for _, table in later)
            asked[option] = (seen, [(then, table / np.maximum(seen, 1.0)[:, None]) for then, table in later])
    order: list[int] = []  # each place after the places its options lead to, as far as none leads back
    met: set[int] = set()
    for start in ways:
        path: list[tuple[int, Iterator[int]]] = []
        if start not in met:
            path.append((start, iter([then for _, later in ways[start].values() for then, _ in later])))
        met.add(start)
        while path:
            place, ahead = path[-1]
            then = next((then for then in ahead if then in ways and then not in met), None)
            if then is None:
                order.append(path.pop()[0])
            else:
                met.add(then)
                path.append((then, iter([further for _, later in ways[then].values() for further, _ in later])))
    rank = {place: at for at, place in enumerate(order)}
    back = any(rank.get(then, -1) >= rank[place] for place in order for _, later in ways[place].values() for then, _ in later)
    shares = [1.0 - charge for charge in charges]
    dearer = [max(0.0, share - price) for share, price in zip(shares, prices)]
    rows, paid, wide = (np.zeros((len(shares), bands)) for _ in range(3))
    taken: dict[int, np.ndarray] = {}

    def swept(held: np.ndarray, into: np.ndarray, share: list[float], unseen: float,
              one: Callable[[int], np.ndarray]) -> None:
        for sweep in range(sweeps if back else 1):
            moved = 0.0
            for place in order:
                for option, (seen, later) in ways[place].items():
                    whole = share[option] * sum(table @ held[then] for then, table in later)
                    into[option] = np.where(seen > 0, whole, unseen)
                new = one(place)
                moved = max(moved, float(np.abs(new - held[place]).max()))
                held[place] = new
            if moved <= WITHIN and sweep:
                break

    def largest(place: int) -> np.ndarray:
        best, which = leaves[place].copy(), np.full(bands, -1)
        for option in ways[place]:
            which = np.where(rows[option] > best, option, which)
            best = np.fmax(best, rows[option])
        taken[place] = which
        return best

    def following(place: int) -> np.ndarray:
        got = leaves[place].copy()
        for option in ways[place]:
            got = np.where(taken[place] == option, paid[option], got)
        return got

    weighed = leaves.copy()  # what the rule weighs: the charges and the prices taken off
    swept(weighed, rows, dearer, math.nan, largest)
    swept(leaves.copy(), paid, shares, 0.0, following)  # what is paid at the charges alone, following that rule
    for place in order:  # the squared standard error of each option's worth
        for option, (seen, later) in ways[place].items():
            mean = np.nan_to_num(rows[option])
            square = dearer[option] ** 2 * sum(table @ weighed[then] ** 2 for then, table in later)
            among = np.clip(mean, 0.0, 1.0)  # with few counts the scatter is pulled toward the widest there is
            scatter = (seen * np.maximum(square - mean ** 2, 0.0) + pull * among * (1.0 - among)) / (seen + pull)
            wide[option] = scatter / np.maximum(seen, 1.0)
    cells[:] = np.concatenate([leaves.reshape(-1), rows.reshape(-1), paid.reshape(-1), wide.reshape(-1)])


def _cell(valued: Tables, part: int, option: int, band: int) -> float:
    return float(valued["cells"][(valued["places"] + part * valued["options"] + option) * valued["bands"] + band])


def _judged(valued: Tables, place: int, chance: float) -> tuple[float, float]:
    at = 2 * (place * valued["bands"] + _band(chance, valued["bands"]))
    return (valued["answers"][at], valued["answers"][at + 1]) if at < len(valued["answers"]) else (0.0, 0.0)


def asking_answer(valued: Tables, place: int, chance: float, stated: float) -> float:
    given, paid = _judged(valued, place, chance)
    return float((paid + valued["pull"] * stated) / (given + valued["pull"]))


def asking_offer(valued: Tables, place: int, chance: float, stated: float, open: Sequence[int],  # noqa: A002
                 told: float) -> dict[str, Any]:
    band, held = _band(chance, valued["bands"]), asking_answer(valued, place, chance, stated)
    known = []
    for at, option in enumerate(open):
        worth = _cell(valued, 0, option, band)
        if not math.isnan(worth):
            leaf = float(valued["cells"][place * valued["bands"] + band])
            known.append((min(worth, held) if worth <= leaf + WITHIN else worth, at))
    taken = -1
    if told < 0.0:
        if known:
            held, taken = max(known, key=lambda one: one[0])
        return {"choice": taken, "worth": held}
    wide = held * (1.0 - held) / (_judged(valued, place, chance)[0] + valued["pull"])
    for worth, at in known:
        scatter = _cell(valued, 2, open[at], band)
        if worth - held > told * math.sqrt(wide + scatter):
            held, wide, taken = worth, scatter, at
    return {"choice": taken, "worth": held}


def asking_had(valued: Tables, place: int, chance: float, stated: float, open: Sequence[int],  # noqa: A002
               told: float) -> float:
    offer, answer = asking_offer(valued, place, chance, stated, open, told), asking_answer(valued, place, chance, stated)
    if offer["choice"] < 0 or offer["worth"] <= answer:
        return answer
    return _cell(valued, 1, open[offer["choice"]], _band(chance, valued["bands"]))


def _read(chance: np.ndarray, power: float) -> np.ndarray:
    odds = np.log(np.clip(chance, 1e-9, 1.0 - 1e-9) / np.clip(1.0 - chance, 1e-9, 1.0))
    read: np.ndarray = 1.0 / (1.0 + np.exp(-odds / power))
    return read


def sureness_read(stated: np.ndarray, power: float, output: np.ndarray) -> None:
    output[:] = _read(stated, power)


def sureness_drift(before: Numbers, after: Numbers, power: float) -> dict[str, float]:
    change = _read(np.array(after), power) - _read(np.array(before), power)
    return {"mean": float(change.mean()), "deviation": float(change.std() / math.sqrt(len(change)))}


def sureness_power(before: Numbers, after: Numbers, errors: float) -> float:
    if len(before) < 2:
        return 1.0

    def drift(power: float) -> tuple[float, float]:
        found = sureness_drift(before, after, power)
        return found["mean"], found["deviation"]

    first, error = drift(1.0)
    if abs(first) <= errors * error:
        return 1.0
    last, power = first, 1.0
    for step in GRID[1:]:  # a rising chance is too modest: the power lies below one
        held, power = power, float(1.0 / step if first > 0.0 else step)
        mean, error = drift(power)
        if mean * first <= 0.0:  # past the root: the root itself, and no further
            return float(held * (power / held) ** (last / (last - mean)))
        if abs(mean) <= errors * error:
            return power
        last = mean
    return power


def sources_chances(weights: Numbers, words: Numbers, output: np.ndarray) -> None:
    score = np.zeros(len(output))
    for weight, word in zip(weights, np.asarray(words, dtype=np.float64).reshape(len(weights), -1)):
        score += weight * word
    if not math.isfinite(float(score.max())):
        raise TrustError("the scores of the answers are not finite")
    raised = np.exp(score - score.max())
    output[:] = raised / raised.sum()
