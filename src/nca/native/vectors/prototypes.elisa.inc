"""Prototypes of the categories of cases that are measured as vectors (THEORY §36.49 to §36.54)."""
include "./measuring.elisa.inc"
include "../prototypes/growing.elisa.inc"

# The labels of the cases, numbered from 0 in the order in which they come.
struct LabelledVectors:
    labels: darray[i64]
    classes: i64

module VectorPrototypes:
    public:
        def told(reason: GrowthError) -> VectorError:
            match reason:
                GrowthError.Malformed: VectorError.Malformed
                GrowthError.Numeric: VectorError.Distant

        # The prototypes of each category, at most `allowance` for one. Vectors without numbers have one that has none either.
        def of_each(values: view[f64], width: usize, cases: LabelledVectors&, allowance: i64, steps: i64) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            return [] if width == 0
            catch PrototypeGrowing::of_each(values, width, cases.labels[:], cases.classes, allowance, steps):
                prototypes: prototypes
                error reason: raise told(reason)

        # The same without those that are alike. All of them, also these, may be at most `most`.
        def fitted(measured: MeasuredVectors&, cases: LabelledVectors&, most: i64, allowance: i64, steps: i64) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Crowded if cases.classes > most
            return [] if measured.width == 0
            prototypes: darray[f64] = try of_each(measured.values[:], measured.width, cases, allowance, steps)
            raise VectorError.Crowded if (prototypes.count / measured.width).i64() > most
            PrototypeGrowing::distinct(prototypes[:], measured.width)

        # The place of the nearest prototype, of those as near the first.
        def nearest(vector: view[f64], prototypes: view[f64]) -> i64 error[VectorError] can[Abort.Panic]:
            return 0 if vector.len == 0
            catch Prototypes::closest(vector, prototypes):
                place: place.i64()
                PrototypeError.Shape: raise VectorError.Malformed
                PrototypeError.Numeric: raise VectorError.Distant
