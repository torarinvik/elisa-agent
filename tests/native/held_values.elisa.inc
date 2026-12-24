"""
Values of numbers and two to four experts of a test's own beside learned ones, for programs without Python.
"""
include "learned/experts.elisa"

struct Values:
    kept: mutable darray[darray[f64]]

def keep(values: mutable Values&, numbers: view[f64]) -> ValueNumber can[Memory.Allocate]:
    values.kept.push(numbers.clone())
    ValueNumber{number: values.kept.count.i64() - 1}

handler static HeldValues(values: mutable Values&) for LearnedHost:
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64:
        for case in 0..<cases.count:
            answers[case] <- said(values, expert.number, cases.values[case * cases.arity:(case + 1) * cases.arity])
        cases.count
    def key(value: ValueNumber) -> ValueKey?:
        ValueKey{number: values.kept[value.number][0].usize()} if values.kept[value.number].count == 1 else null
    def labelled(key: ValueKey) -> ValueNumber?:
        made: f64[1] = [key.number.f64()]
        keep(values, made[:])
    def read(value: ValueNumber, numbers: mutable darray[f64]&) -> usize?:
        numbers.extend(values.kept[value.number][:])
        values.kept[value.number].count
    def number(made: f64) -> ValueNumber?:
        held: f64[1] = [made]
        keep(values, held[:])
    def vector(made: view[f64]) -> ValueNumber?:
        keep(values, made)
    def code(made: usize) -> ValueNumber?:
        held: f64[1] = [made.f64()]
        keep(values, held[:])
    def pair(left: ValueNumber, right: ValueNumber) -> ValueNumber?:
        both: darray[f64] = [values.kept[left.number][0], values.kept[right.number][0]]
        keep(values, both[:])

# Expert 0 gives its first value, 1 the second, 2 the first times ten, 3 both.
def said(values: mutable Values&, expert: i64, given: view[ValueNumber]) -> ValueNumber can[Memory.Allocate, Abort.Panic]:
    first: f64 = values.kept[given[0].number][0]
    second: f64 = values.kept[given[1].number][0] if given.len > 1 else 0.0
    made: darray[f64] = [first, second] if expert == 3 else [first * 10.0 if expert == 2 else (second if expert == 1 else first)]
    keep(values, made[:])

handler static Host(learned: LearnedParts&, values: mutable Values&) for ExpertHost:
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64:
        can LearnedHost with HeldValues(values):
            return LearnedHost.run(expert, cases, answers, asks)
    def work(operation: OperationNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64:
        can LearnedHost with HeldValues(values):
            return LearnedExperts::work(learned, operation, cases, answers)
    def choose(operation: OperationNumber, cases: CaseTable, choices: mutable view[i64]) -> i64:
        can LearnedHost with HeldValues(values):
            return LearnedExperts::choose(learned, operation, cases, choices)

def added(state: mutable CatalogState&, arity: i64, cost: f64) -> void can[Memory.Allocate, Abort.Panic]:
    nothing: EffectNumber[1] = [EffectNumber{number: 0}]
    catch Catalogs::add(state, arity, DeclaredEffects{known: true, effects: nothing[0:0]}, cost):
        made: return
        error _: panic("refused")

def key(number: usize) -> ValueKey:
    ValueKey{number: number}

def expert(number: i64) -> ExpertNumber:
    ExpertNumber{number: number}

# What an expert says of these cases, of two values each.
def asked(learned: LearnedParts&, catalog: CatalogState&, values: mutable Values&, given: view[ValueNumber], expert: ExpertNumber) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
    answers: mutable darray[ValueNumber] = [ValueNumber{number: -1} for _ in 0..<given.len / 2]
    ends: mutable darray[CaseEnd] = [CaseEnd.Waiting for _ in answers]
    nothing: EffectNumber[1] = [EffectNumber{number: 0}]
    can ExpertHost with Host(learned, values):
        catch Dispatch::run(catalog, catalog.revision, expert, DeclaredEffects{known: true, effects: nothing[0:0]}, Allowance{calls: 1000}, CaseTable{values: given, arity: 2, count: answers.count.i64()}, answers[:], ends[:]):
            report: return answers
            error _: return []

def keys_of(values: Values&, answers: view[ValueNumber]) -> darray[ValueKey] can[Memory.Allocate, Abort.Panic]:
    [key(values.kept[answer.number][0].usize()) for answer in answers]
