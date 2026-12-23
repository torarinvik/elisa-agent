"""
How experts are made of others, and what is learned beside them (THEORY §36).
"""
include "../runtime/dispatching.elisa.inc"

# What equal values share. The host gives the number, and gives it again for as long as it uses what was learned. Which values
# are equal is the host's to say. Labels are values too, and have keys.
struct ValueKey:
    number: usize

# What a key stands for or leads to.
struct Keyed[T]:
    key: ValueKey
    target: T

# What a tree says where it ends.
enum NodeAnswer:
    Label(label: ValueKey)
    # The code of the state that the node stands for.
    Code(code: usize)

# A node of a tree. Children are the places of nodes after it.
enum DecisionNode:
    # Goes on at the child for what the feature says, or gives the answer where there is none.
    Asks(feature: usize, answer: NodeAnswer, children: darray[Keyed[usize]])
    Gives(answer: NodeAnswer)

# Work on one value that is learned beside experts.
enum LearnedWork:
    # The label of a key, and `otherwise` for every other.
    Table(labels: darray[Keyed[ValueKey]], otherwise: ValueKey)
    # The products of a vector's numbers up to a degree, by their degree and then by the places of what they multiply. There
    # may be `most` of them.
    Products(dimension: usize, degree: usize, most: usize)
    # The scalar product with a direction.
    Projection(direction: darray[f64])
    # How many of these cuts, which rise, a number is not below.
    Cuts(cuts: darray[f64])
    # The place of the nearest of these centers, which stand end to end, and the first of several as near.
    Nearest(dimension: usize, centers: darray[f64])

# All parts but the head of `Decoded` take what the whole takes.
enum Learned:
    # What `head` says of what `feature` says.
    Decoded(feature: ExpertNumber, head: ExpertNumber)
    # What learned work makes of what `measurement` says.
    Measured(measurement: ExpertNumber, work: LearnedWork)
    # What learned work makes of the one value that the expert takes: a head for others.
    Applied(work: LearnedWork)
    # Both answers as one value, `left` first.
    Joint(left: ExpertNumber, right: ExpertNumber)
    # The label for what `feature` says, or else what `incumbent` says, which is asked only then.
    Corrected(incumbent: ExpertNumber, feature: ExpertNumber, labels: darray[Keyed[ValueKey]])
    # What the specialist for the region says that `feature` names, or else `incumbent`. Only one of them is asked.
    Regional(incumbent: ExpertNumber, feature: ExpertNumber, regions: darray[Keyed[ExpertNumber]])
    # Asks features from the first node on, each only once it is come to.
    Tree(features: darray[ExpertNumber], nodes: darray[DecisionNode])

error LearnedError:
    # The catalog refuses the steps.
    Refused(reason: CatalogError)
    # A key stands twice.
    Twice(key: ValueKey)
    # A node leads to itself, to one before it, to one that has a parent or to none, or asks a feature that there is not.
    Node(place: usize)
    # Numbers are not finite, cuts do not rise, lengths do not fit the dimension, or there are more products than there may be.
    Numbers

# The host's own experts and its values. One effect, since a handler of both changes the same values. Null stops the case.
effect LearnedHost:
    # As `ExpertHost.run`, for the experts that the host runs.
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64
    # The key of a value. One that equals no other has none, and is then in no table.
    def key(value: ValueNumber) -> ValueKey?
    def labelled(key: ValueKey) -> ValueNumber?
    # Adds the numbers of a value, which is a number or a vector, and says how many.
    def read(value: ValueNumber, numbers: mutable darray[f64]&) -> usize?
    def number(made: f64) -> ValueNumber?
    def vector(made: view[f64]) -> ValueNumber?
    def code(made: usize) -> ValueNumber?
    def pair(left: ValueNumber, right: ValueNumber) -> ValueNumber?
