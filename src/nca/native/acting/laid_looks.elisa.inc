"""Looks whose chances follow one another in one array, as callers from C and Python give them."""
include "../public/acting/looking.elisa"

module LaidLooks:
    private:
        # Each look takes a row over its outcomes for each world.
        def read(worlds: usize, chances: view[f64], outcomes: view[i64], prices: view[f64]) -> darray[WorldLook] error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if outcomes.len != prices.len or worlds == 0
            for place, count in outcomes.enumerate() |looks: darray[WorldLook] = [], start: usize = 0| -> looks:
                raise LookingError.Shape if count < 0 or count.usize() > (chances.len - start) / worlds
                end: usize = start + worlds * count.usize()
                looks.push(WorldLook{chances: chances[start:end], outcomes: count.usize(), price: prices[place]})
                start <- end

    public:
        # The look that adds most to acting for its price, or -1 where none adds more than it costs.
        def chosen(belief: view[f64], worths: view[f64], chances: view[f64], outcomes: view[i64], prices: view[f64], opportunities: i64) -> i64 error[LookingError] can[Memory.Allocate, Abort.Panic]:
            looks: darray[WorldLook] = try read(belief.len, chances, outcomes, prices)
            best: usize = get (try Looking::chosen(belief, worths, looks[:], opportunities)) else return -1
            best.i64()
