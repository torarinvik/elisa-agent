# Theory

Mathematical foundations of the agent: composing modules, planning routes,
answering selectively under a risk target, and decoding by the input format.
Theorems are numbered by section.

This is the theory index. Chapters are organized by topic rather than date;
section and theorem numbers remain stable across files. Follow a chapter
link for its definitions, arguments, and results.

## Foundations and composition

- [1. Types and contracts](theory/foundations/01-types-and-contracts.md)
- [2. Planning](theory/foundations/02-planning.md)
- [3. Routing stability](theory/foundations/03-routing-stability.md)
- [4. Compositional reliability](theory/reliability/04-compositional-reliability.md)
- [5. Reliability under distribution shift](theory/reliability/05-reliability-under-distribution-shift.md)

## Evaluation and module growth

- [6. Algorithms of the handwritten-arithmetic pipeline](theory/studies/06-algorithms-of-the-handwritten-arithmetic-pipeline.md)
- [7. Measuring accumulation](theory/studies/07-measuring-accumulation.md)
- [8. Explicit route upgrades](theory/evidence/08-explicit-route-upgrades.md)
- [9. Module substitution](theory/evidence/09-module-substitution.md)
- [10. Complementarity](theory/studies/10-complementarity.md)
- [11. Evaluation methodology](theory/studies/11-evaluation-methodology.md)

## Runtime, efficiency, and uncertainty

- [12. Lazy loading and scalable discovery](theory/foundations/12-lazy-loading-and-scalable-discovery.md)
- [13. Efficiency](theory/foundations/13-efficiency.md)
- [14. Kernel-mediated requests and refinement](theory/foundations/14-kernel-mediated-requests-and-refinement.md)
- [15. Normalization against shift](theory/reliability/15-normalization-against-shift.md)
- [16. Knowing when to be unsure](theory/reliability/16-knowing-when-to-be-unsure.md)
- [17. Calibration under distribution shift](theory/reliability/17-calibration-under-distribution-shift.md)

## Structured reasoning and selective computation

- [18. A second domain: noisy Boolean formulas](theory/studies/18-a-second-domain-noisy-boolean-formulas.md)
- [19. Error detection by the format](theory/decoding/19-error-detection-by-the-format.md)
- [20. Higher-order experts and budgeted requests](theory/foundations/20-higher-order-experts-and-budgeted-requests.md)
- [21. Decoding by the format](theory/decoding/21-decoding-by-the-format.md)
- [22. Abstaining early](theory/reliability/22-abstaining-early.md)
- [23. Efficient decoding](theory/decoding/23-efficient-decoding.md)
- [24. When the prior is wrong](theory/decoding/24-when-the-prior-is-wrong.md)

## Adaptive computation and prior models

- [25. Which word to climb, and when to stop](theory/reliability/25-which-word-to-climb-and-when-to-stop.md)
- [26. Composing cascades](theory/reliability/26-composing-cascades.md)
- [27. Priors as experts](theory/decoding/27-priors-as-experts.md)

## Distribution and composition

- [28. Packages as experts](theory/foundations/28-packages-as-experts.md)
- [29. Types as objects](theory/foundations/29-types-as-objects.md)
- [30. Selection by evidence](theory/evidence/30-selection-by-evidence.md)
- [31. Composing uncertainty](theory/reliability/31-composing-uncertainty.md)
- [32. Trust](theory/evidence/32-trust.md)
- [33. Per-input risk on any route](theory/reliability/33-per-input-risk.md)
- [34. Compiled routes](theory/foundations/34-compiled-routes.md)
- [35. Calibration audits](theory/reliability/35-calibration-audits.md)
- [36. Acquiring experts](theory/evidence/36-acquisition.md)
- [36.26–36.55. Regional expert acquisition](theory/evidence/36-regional-acquisition.md)
- [36.56–36.74. Interface alignment and feature construction](theory/evidence/36-interface-acquisition.md)
- [37. Calibration by groups of inputs](theory/reliability/37-grouped-calibration.md)
- [38. In-situ audits](theory/reliability/38-in-situ-audits.md)
- [39. Answering over alternatives](theory/reliability/39-alternatives.md)
- [40. Audits by agreement](theory/reliability/40-agreement-audits.md)
- [41. Verification](theory/reliability/41-verification.md)
- [42. Working state and bounded streams](theory/foundations/42-working-state.md)
- [43. Durable typed episodic records](theory/foundations/43-episodic-memory.md)
- [44. What failed search establishes](theory/foundations/44-search-failure.md)
- [45. Priors over a growing library](theory/foundations/45-search-priors.md)
- [46. Learning consequences and planning](theory/foundations/46-learned-transitions.md)
- [47. Product hypothesis implementation](theory/foundations/47-product-hypotheses.md)
- [48. Identifying composition from final answers](theory/foundations/48-identifiability.md)
- [49. Allocating search across goals](theory/foundations/49-search-allocation.md)
- [50. Shared behaviour tables](theory/foundations/50-shared-tables.md)
- [51. Learning state machines from queries](theory/foundations/51-state-machines.md)
- [52. Teaching by takeover](theory/foundations/52-teaching-by-takeover.md)
- [53. Judgements that carry across observations](theory/foundations/53-judgements-across-observations.md)
- [54. Choosing what to look at](theory/foundations/54-choosing-what-to-look-at.md)
- [55. Relations between what is read](theory/foundations/55-relations.md)
- [56. Looking ahead](theory/foundations/56-looking-ahead.md)
- [57. Wholes judged by their parts](theory/foundations/57-wholes.md)
- [58. The same under a renaming](theory/foundations/58-the-same-under-a-renaming.md)
- [59. Relations found, not given](theory/foundations/59-relations-found.md)
- [60. A situation completed from itself](theory/foundations/60-completed-from-itself.md)
- [61. How many experts, and how large](theory/foundations/61-how-many-and-how-large.md)
- [62. Answers composed along a chain](theory/foundations/62-answers-composed-along-a-chain.md)
- [63. Places of ports and a rule read round a place](theory/foundations/63-places-of-ports-and-a-rule-read-round-a-place.md)
- [64. Working memory: what looking back is served](theory/foundations/64-working-memory.md)
- [65. Experiments that tell rules apart](theory/foundations/65-experiments-that-tell-rules-apart.md)
- [66. A trunk of blocks that are never taught twice](theory/foundations/66-a-trunk-of-blocks.md)
- [67. Sub-goals counted from paid trials](theory/foundations/67-sub-goals-counted-from-paid-trials.md)
- [68. Payment read off what a press is foretold to change](theory/foundations/68-payment-read-off-what-a-press-is-foretold-to-change.md)
- [69. Looking where the picture is unusual](theory/foundations/69-looking-where-the-picture-is-unusual.md)
- [70. Payment within so many presses](theory/foundations/70-payment-within-so-many-presses.md)
- [71. Choosing between readings by the payments they foretold](theory/foundations/71-choosing-between-readings-by-the-payments-they-foretold.md)
- [72. Looking ahead through states foretold](theory/foundations/72-looking-ahead-through-states-foretold.md)
- [73. What a memory has to hold, find and follow](theory/foundations/73-what-a-memory-has-to-hold-find-and-follow.md)
- [74. Lessons from what follows a judged press](theory/foundations/74-lessons-from-what-follows-a-judged-press.md)
- [75. A read by the newest match](theory/foundations/75-a-read-by-the-newest-match.md)
- [76. Putting out or thinking on](theory/foundations/76-putting-out-or-thinking-on.md)
- [76 (continued). Asking while unsure](theory/foundations/76b-asking-while-unsure.md)
- [77. Teaching on as lessons grow](theory/foundations/77-teaching-on-as-lessons-grow.md)
- [78. A reading repeated](theory/foundations/78-a-reading-repeated.md)
- [79. Readers given whole plays](theory/foundations/79-readers-given-whole-plays.md)
- [80. A reading by which things recur](theory/foundations/80-a-reading-by-which-things-recur.md)
- [81. A skill passed along a chain](theory/foundations/81-a-skill-passed-along-a-chain.md)
- [82. Rules learned by parts and exchanged](theory/foundations/82-rules-learned-by-parts-and-exchanged.md)
- [82 (continued). Parts believed by signs](theory/foundations/82b-parts-believed-by-signs.md)

## Choosing experts

- [83. Which experts to ask](theory/routing/83-which-experts-to-ask.md)
- [84. Routers that call routers](theory/routing/84-routers-that-call-routers.md)

## Memory that pages

- [85. What to keep resident, learned in hindsight](theory/memory/85-what-to-keep-resident.md)

## Changing and adding experts

- [86. When to change an expert, and when to make something new](theory/adapting/86-when-to-change-and-when-to-add.md)

## Exploring and practising

- [87. What to explore and what to practise](theory/exploring/87-what-to-explore-and-practise.md)

## Beliefs about the world

- [88. Competing explanations, revised as evidence arrives](theory/believing/88-competing-explanations.md)

## Acting on what is believed

- [89. Acting on what is believed](theory/acting/89-acting-on-what-is-believed.md)

## Agency

- [90. Meaningful choice, for oneself and for others](theory/agency/90-meaningful-choice.md)
- [92. What others want, from what they do](theory/agency/92-what-others-want.md)

## Causes

- [91. Watching, doing, and what would have been](theory/causes/91-watching-doing-and-what-would-have-been.md)

## The native expert interface

- [93. Manifests carried by expert libraries](theory/interface/93-manifests-in-expert-libraries.md)
- [94. The agent stepped by a host](theory/interface/94-live-loop.md)
