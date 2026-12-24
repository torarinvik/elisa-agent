"""
Asking an expert about many rows of inputs, of which a host may have answers already and may want to hear each.
"""
include "../public/case_host.elisa"
include "../planner/rows.elisa.inc"

module FollowedCases:
    public:
        # The answer to each row, or null where there is none. If the run is followed, `cases` says which case each row belongs to,
        # and `wanted` what is done with its answer, or nothing where all of it is wanted.
        def asked(expert: ExpertNumber, table: CaseTable, cases: view[i64], wanted: view[CaseDemand], followed: bool) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            return answers_to(expert, table) if not followed or table.count == 0
            answers: darray[ValueNumber?] = answers_once(expert, table, cases) can Global{Read,Write}
            heard(expert, table, cases, wanted, answers[:])
            answers

    private:
        def answers_to(expert: ExpertNumber, table: CaseTable) -> darray[ValueNumber?] can[CaseHost, Memory.Allocate, Abort.Panic]:
            answers: mutable darray[Asked] = [Asked.Failed for _ in 0..<table.count]
            if answers.count > 0:
                CaseHost.invoke_all(expert, table, answers[:])
            [message(answer) for answer in answers]

        # The same for a host that follows, which hears first which cases it is about.
        def asked_for(expert: ExpertNumber, table: CaseTable, cases: view[i64]) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, Memory.Allocate, Abort.Panic]:
            CaseFollowing.asking(expert, cases)
            answers_to(expert, table)

        def message(answer: Asked) -> ValueNumber?:
            match answer:
                Asked.Answered(message): message
                _: null

        # Asks once about rows that are alike, and not at all where the host has the answer.
        def answers_once(expert: ExpertNumber, table: CaseTable, cases: view[i64]) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            keys: mutable darray[i64] = [0 for _ in 0..<table.count]
            if CaseFollowing.alike(expert, table, keys[:]):
                places, firsts = numbered(keys[:])
                distinct: darray[ValueNumber?] = answers_by_key(expert, table, cases, keys[:], firsts[:]) can Global{Read,Write}
                [distinct[place] for place in places]
            else:
                asked_for(expert, table, cases)

        # The answer to each key, which stands first in the row of `firsts`.
        def answers_by_key(expert: ExpertNumber, table: CaseTable, cases: view[i64], keys: view[i64], firsts: view[i64]) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            known: mutable darray[ValueNumber?] = [null for _ in firsts]
            _ = |known|
                asked: darray[i64] = [keys[row] for row in firsts]
                CaseFollowing.kept(expert, asked[:], known[:])
            fresh: darray[ValueNumber?] =
                open: darray[i64] = [row for place, row in firsts.enumerate() if known[place] == null]
                answers_kept(expert, table, cases, keys, open[:]) can Global{Read,Write}
            for answer in known |answers: darray[ValueNumber?] = [], at: usize = 0| -> answers:
                answers.push(answer if answer != null else fresh[at])
                at <- at + (1 if answer == null else 0)

        # The answers to these rows, for which the host had none and which it keeps.
        def answers_kept(expert: ExpertNumber, table: CaseTable, cases: view[i64], keys: view[i64], rows: view[i64]) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            answers: darray[ValueNumber?] =
                values: darray[ValueNumber] = values_of(table, rows)
                owners: darray[i64] = [cases[row] for row in rows]
                asked_for(expert, CaseTable{values: values[:], arity: table.arity, count: rows.len.i64()}, owners[:])
            _ =
                asked: darray[i64] = [keys[row] for row in rows]
                CaseFollowing.keep(expert, asked[:], answers[:]) can Global{Read,Write}
            answers

        # What the expert is given in these rows.
        def values_of(table: CaseTable, rows: view[i64]) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [table.values[rows[at / table.arity] * table.arity + at % table.arity] for at in 0..<rows.len.i64() * table.arity]

        # Which of the different keys each row has, by the order in which they come, and the row where each comes first.
        def numbered(keys: view[i64]) -> (places: darray[i64], firsts: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for row, key in keys.enumerate() |known: NumberMap = NumberMaps::empty(), places: darray[i64] = [], firsts: darray[i64] = []| -> (places, firsts):
                if not NumberMaps::holds(&known, key):
                    NumberMaps::put(&known, key, firsts.count.i64())
                    firsts.push(row.i64())
                places.push(NumberMaps::found(&known, key, 0))

        # Tells the host of the rows that have an answer.
        def heard(expert: ExpertNumber, table: CaseTable, cases: view[i64], wanted: view[CaseDemand], answers: view[ValueNumber?]) -> void can[CaseFollowing, Memory.Allocate, Abort.Panic]:
            rows: darray[i64] = [row.i64() for row, answer in answers.enumerate() if answer != null]
            values: darray[ValueNumber] = values_of(table, rows[:])
            owners: darray[i64] = [cases[row] for row in rows]
            matters: darray[AnswerDemand] = [wanted[row].matters if wanted.len > 0 else AnswerDemand.Everything for row in rows]
            given: darray[ValueNumber] = [known for answer in answers if answer is known]
            if rows.count > 0:
                CaseFollowing.answered(expert, CaseTable{values: values[:], arity: table.arity, count: rows.count.i64()}, owners[:], matters[:], given[:])
