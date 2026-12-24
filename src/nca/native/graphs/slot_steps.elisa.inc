"""Asking an expert in a library that calls its slots (`abi/expert_abi.elisa`)."""
include "../abi/expert_abi.elisa"

extend Native:
    private:
        # ABI 3 is ABI 2 with the expert's slot calls; the spans follow `invoke_ports`.
        @inline(always)
        def invoke_with_slots(entry: void&, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64, table: SlotCalls&) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires offset >= 0 and capacity > 0 and capacity <= storage.len.i64() - offset
            can ExpertPorts with SlottedPorts(entry, table):
                inputs: view[u8] = storage[:offset] if local else arena
                port_step(inputs, starts, stops, previous, storage[offset:offset + capacity])

        handler static SlottedPorts(entry: void&, table: SlotCalls&) for ExpertPorts:
            def apply(bytes: u8&, size: usize, first: i64&, last: i64&, count: usize, prior: u8&, prior_length: usize, output: mutable u8&, capacity: usize, confidence: mutable f64&) -> i64:
                entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&, SlotCalls&) -> i64](bytes, size, first, count, last, count, prior, prior_length, output, capacity, confidence, table) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
