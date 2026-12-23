"""
Heads fitted on what features say, and features refined where no head is right on every case (THEORY §36.40, §36.44).
"""

error HeadError:
    # A limit is out of its range, or more features are given than may be.
    Malformed
    # The caller could not go on, or gave more than was asked for.
    Stopped

effect HeadCaller:
    # Fits heads on what a feature says of every case, at most `most`, and says how many there are, or less than 0 to stop.
    # The heads and the feature are the ones that the next questions are about.
    def fit(feature: i64, most: i64) -> i64

    # Whether a head is right on a case, 1 or 0, or less to stop.
    def right(head: i64, case: i64) -> i64

    # What a head costs. What is no number stops the call.
    def cost(head: i64) -> f64

    # Proposes features in place of the one in hand, at most `most`, from its best head or -1, and says how many. They have the
    # numbers after those of the features there were.
    def refine(feature: i64, head: i64, most: i64) -> i64

struct HeadRule:
    # How many features there are to begin with, and how many there may ever be.
    features: i64
    most_features: i64
    # How many heads are fitted on each, and how many times features are refined.
    most_heads: i64
    most_refinements: i64
    cases: i64

# The best head of a feature or -1, and on how many cases it is right.
struct BestHead:
    head: i64
    right: i64

module HeadSearch:
    private:
        def counted(count: i64, most: i64) -> i64 error[HeadError]:
            raise HeadError.Stopped if count < 0 or count > most
            count

        def right_on(head: i64, cases: i64) -> i64 error[HeadError] can[HeadCaller]:
            for case in 0..<cases |right: i64 = 0| -> right:
                told: i64 = HeadCaller.right(head, case)
                raise HeadError.Stopped if told < 0
                right <- right + (1 if told != 0 else 0)

        # The head that is right most often, of these the one that costs least and of these the first.
        def best(heads: i64, cases: i64) -> BestHead error[HeadError] can[HeadCaller]:
            for head in 0..<heads |found: BestHead = BestHead{head: -1, right: 0}, least: f64 = 0.0| -> found:
                right: i64 = try right_on(head, cases)
                cost: f64 = HeadCaller.cost(head)
                raise HeadError.Stopped if cost != cost
                if found.head < 0 or right > found.right or (right == found.right and cost < least):
                    found <- BestHead{head: head, right: right}
                    least <- cost

        # Fits heads on a feature and refines it where none of them is right on every case and there is room. How many further
        # features this gave, or -1 where it was not refined.
        def fitted(feature: i64, room: i64, rule: HeadRule&) -> i64 error[HeadError] can[HeadCaller]:
            found: BestHead =
                heads: i64 = try counted(HeadCaller.fit(feature, rule.most_heads), rule.most_heads)
                return -1 if room == 0
                try best(heads, rule.cases)
            return -1 if found.right >= rule.cases
            try counted(HeadCaller.refine(feature, found.head, room), room)

    public:
        # Fits heads on every feature, those given first and then the refined ones in the order in which they came, and says how
        # many features there were.
        def searched(rule: HeadRule&) -> i64 error[HeadError] can[HeadCaller]:
            raise HeadError.Malformed if rule.features < 0 or rule.features > rule.most_features or rule.most_heads < 1 or rule.most_refinements < 0 or rule.cases < 1
            while feature < features |feature: i64 = 0, features: i64 = rule.features, refinements: i64 = 0| -> features:
                features, refinements <-
                    further: i64 = try fitted(feature, (rule.most_features - features if refinements < rule.most_refinements else 0), rule)
                    (features + further, refinements + 1) if further >= 0 else (features, refinements)
                feature <- feature + 1
