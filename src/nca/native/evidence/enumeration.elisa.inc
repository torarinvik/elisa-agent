# Queries of a small causal model by going through every choice of its noises (§91.1). The caller makes the values.
include "./choices.elisa.inc"

extern log(x: f64) -> f64
extern exp(x: f64) -> f64
extern log1p(x: f64) -> f64

struct WeighedCases:
    # For each case the place of every variable's noise among its own, and the logarithm of the case's chance.
    choices: darray[i64]
    masses: darray[f64]

module CaseEnumeration:
    private:
        const MostCases: i64 = 0x4000000000000000

        # For each variable how many cases follow one another with the same noise of it, and before them how many cases
        # there are.
        def strides(ends: view[i64]) -> darray[i64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            backwards: darray[i64] =
                for place in 0..<ends.len |strides: darray[i64] = [1]| -> strides:
                    count: i64 =
                        variable: usize = ends.len - 1 - place
                        ends[variable] - (ends[variable - 1] if variable != 0 else 0)
                    raise EvidenceError.Shape if count < 0 or (count != 0 and strides[place] > MostCases / count)
                    strides.push(strides[place] * count)
            [backwards[ends.len - place] for place in 0..=ends.len]

        # The logarithm of each value's summed chance.
        def totals(values: view[i64], masses: view[f64], count: usize) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            for case, value in values.enumerate() |totals: darray[f64] = [-1.0 / 0.0 for _ in 0..<count]| -> totals:
                totals[value] <- (totals[value] if totals[value] > masses[case] else masses[case]) + log1p(exp(-fabs(totals[value] - masses[case])))

        # Numbers in proportion to those of these logarithms, the greatest being 1.
        def scaled(logarithms: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            peak: f64 = (total if total > highest else highest for total in logarithms with highest: f64 = -1.0 / 0.0)
            [exp(total - peak) for total in logarithms]

        def of_whole(parts: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            whole: f64 = ExactSum::of(parts)
            [part / whole for part in parts]

    public:
        # The cases from FIRST on, at most MOST of them, the last variable's noise changing fastest. ENDS says where each
        # variable's CHANCES end.
        def weighed(ends: view[i64], chances: view[f64], first: i64, most: i64) -> WeighedCases error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if first < 0 or most < 0 or (ends[ends.len - 1] if ends.len != 0 else 0) != chances.len.i64()
            raise EvidenceError.Setting if any chance in chances where not (chance > 0.0)
            steps: darray[i64] = try strides(ends)
            logs: darray[f64] = [log(chance) for chance in chances]
            parts: mutable darray[f64] = [0.0 for _ in ends]
            for case in first..<(steps[0] if steps[0] - first < most else first + most) |choices: darray[i64] = [], masses: darray[f64] = [], parts| -> WeighedCases{choices: choices, masses: masses}:
                for variable in 0..<ends.len |choices, parts|:
                    start: i64 = ends[variable - 1] if variable != 0 else 0
                    choices.push(case / steps[variable + 1] % (ends[variable] - start))
                    parts[variable] <- logs[start + choices[choices.count - 1]]
                masses.push(ExactSum::of(parts[:]))

        # The chance of each value, from the values of the cases that agree with what was seen and those cases' masses.
        def shares(values: view[i64], masses: view[f64], count: usize) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if values.len != masses.len or (any value in values where value < 0 or value.usize() >= count)
            of_whole(scaled(totals(values, masses, count)[:])[:])
