"""
Trees of decisions: whether their nodes hang together, and what their dearest way costs.
"""
include "../public/learned/values.elisa"

module DecisionTrees:
    public:
        # Every node but the first is the child of one before it, and of that one alone.
        def checked(nodes: view[DecisionNode], features: usize) -> void error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            raise LearnedError.Node(0) if nodes.len == 0
            for place, node in nodes.enumerate() |led: mutable darray[bool] = [first == 0 for first in 0..<nodes.len]|:
                raise LearnedError.Node(place) if not led[place]
                if node is DecisionNode.Asks(feature, answer, children):
                    raise LearnedError.Node(place) if feature >= features
                    for child in children |led|:
                        raise LearnedError.Node(place) if child.target <= place or child.target >= nodes.len or led[child.target]
                        led[child.target] <- true

        # Whether every node of a tree but the first is the child of one before it, of that one alone, and asks a feature that there is.
        def sound(nodes: view[DecisionNode], features: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            catch checked(nodes, features):
                _: true
                error _: false

        # What the dearest way from the first node on costs, where asking each feature costs so much. Children come after their
        # parents, as `checked` says.
        def cost(features: view[f64], nodes: view[DecisionNode]) -> f64 can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] =
                for back in 0..<nodes.len |costs: darray[f64] = [0.0 for _ in nodes]| -> costs:
                    place: usize = nodes.len - 1 - back
                    if nodes[place] is DecisionNode.Asks(feature, answer, children):
                        costs[place] <- features[feature] + (max(most, costs[child.target]) for child in children with most: f64 = 0.0)
            costs[0]
