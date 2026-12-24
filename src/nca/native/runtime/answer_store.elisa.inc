"""
How a run on bytes uses results that its host keeps. The host handles the effect; a run without kept results never asks it.
"""
include "../public/expert_number.elisa"

# What a host has of an expert and these inputs.
enum StoredAnswer:
    None
    Kept(bytes: darray[u8], confidence: f64)

effect AnswerStore:
    # The result to use in place of an answer.
    def find(expert: ExpertNumber, inputs: view[view[u8]]) -> StoredAnswer can[Memory.Allocate, Abort.Panic]
    # Takes in what the expert answered after nothing was found.
    def keep(expert: ExpertNumber, inputs: view[view[u8]], bytes: view[u8], confidence: f64) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]

# For a run without kept results.
handler static NothingStored() for AnswerStore:
    def find(expert: ExpertNumber, inputs: view[view[u8]]) -> StoredAnswer:
        StoredAnswer.None

    def keep(expert: ExpertNumber, inputs: view[view[u8]], bytes: view[u8], confidence: f64) -> void:
        return
