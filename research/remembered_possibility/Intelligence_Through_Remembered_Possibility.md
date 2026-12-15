# Intelligence Through Remembered Possibility

**Research handoff for Joshua Matthew Carter (Vybe) · 14 December 2026 · v0.1**  
Status: working hypothesis and proposed experiments. No experimental result or priority claim is implied.

## Start here in the next thread

> Continue my research on intelligence through remembered possibility. Begin with the question below. Preserve the difference between remembering an outcome, remembering how to reproduce it, and learning which relationships made a whole class of outcomes reachable. I want to know whether the third kind of memory can help a system discover further productive relationships, including ones that change how it represents or solves problems. Challenge the premise. Give me the smallest rigorous model, its strongest counterexample, and a reproducible experiment against the strongest simpler alternative. Keep the original objective fixed even if the proposed mechanism fails. Distinguish my conjectures from your additions, prior work, proofs and measured results.

**Vybe’s originating question, verbatim**

> what if ive ben doing this wrong all along? what if instead of trying to generate all of the potential possibilities that are possible, what if the answer is to remember the connections that generated those possibilites in the first place? and in doing so, produces more substantial potential connections to which possibilites are generated?

**The part most likely to get lost is the second sentence’s consequence.** Reusing a connection to produce another answer is the first step. The larger ambition is for that connection to help discover another useful connection. The second discovery should change what the system can do next, including how it discovers.

## 1. The objective and the wager

The objective is to develop the most capable intelligence possible, including the ability to recognize when its own design principles obstruct a solution, revise those principles, and return to the original problem with a better way to solve it. Keep the problem and independent success criteria visible throughout. A system can make a problem disappear by weakening its definition.

The wager is that the history of successful and failed discoveries contains reusable information about **which relationships make particular transformations useful under which conditions**. Preserving that information in executable form might let a bounded system discover more valid solutions per unit of time, computation and memory. It may also help the system diagnose when its existing representation has erased a distinction it needs.

The name *remembered possibility* is shorthand. The system need never have seen the future outcome. It remembers enough of the conditions and relationships behind earlier discoveries to construct or test a route to a new one.

Keep three questions separate.

1. **Access.** Can the system find solutions it could already express, more cheaply or reliably?
2. **Representation.** Can it recover distinctions or introduce operations that its current decision process lacks?
3. **Recursive improvement.** Can it learn a reusable change to the way it discovers and validates those operations, with benefits on subsequent unfamiliar problems?

These are increasingly demanding claims. An improvement on the first is valuable even if the others fail.

## 2. What exactly should survive a discovery?

Imagine a system that finds two plans for the same components. Installing a cover before a connector blocks access. Connecting first works. It could remember several things.

| Memory | What it retains | What to test next |
|---|---|---|
| Outcome | The successful completed assembly | Can it recognize the finished state? |
| Procedure | Connect first, then fit the cover | Can it repeat this sequence? |
| Generative relationship | One action removes a precondition another action still needs | Can it infer a valid order with unfamiliar parts and action names? |
| Discovery method | Compare reversed orders, identify which preconditions changed, then test whether the change explains the failure | Can it discover a different dependency in another system? |

The last two rows are the research target. Suppose a different assembly has a service opening. The connector remains accessible. A rigid ordering rule would invent a restriction. An executable relationship can check whether access is actually lost. A further discovery might be that an apparently lost precondition can be restored through a third action. That changes a blanket prohibition into a search for a recovery path.

A record should preserve enough evidence to challenge its own generalization. Store a successful example, a near miss, a case in which the rule does not apply, the information needed to distinguish them, and links to the source traces. If there is only one example, label the rule provisional. Many explanations can fit one success.

## 3. A minimal model to argue with

This formalization is a proposal for the next investigation. It is not a definition of intelligence.

Let h be the observable history, x = φ(h) the current representation, G the available operations, R a collection of reusable relationships, M the evidence store, and B the total resource budget. Use an external task verifier V that the system cannot rewrite during the test.

A relationship r includes input roles, an applicability test κ, a constructor F, predicted effects, known exceptions, cost and evidence. Binding operations g₁,…,gₖ to those roles can produce a candidate operation, plan, diagnostic or proposed refinement.

    candidates(x) = { Fᵣ(x, g₁,…,gₖ) | r ∈ R, gᵢ ∈ G, κᵣ(x, g₁,…,gₖ) permits the binding }

This expression describes an implicit set. The implementation retrieves a few promising bindings within B. It need not construct the entire set. When applicability is uncertain, the system can spend budget testing it. Keep “unknown” distinct from “forbidden.”

A trial proceeds as follows.

1. Retrieve relevant relationships using the goal, observed state and unresolved constraints. Log the alternatives actually considered.
2. Bind roles and predict which operations will become available, unavailable or recoverable. Test the prediction against the environment.
3. Preserve evidence from successes and failures. Propose a revised relationship or a new diagnostic. Compare it with an equally resourced simpler explanation.
4. Promote a candidate only after independent checks. Track regressions, retain its parent version and make rollback possible.
5. On a new task, measure whether the promoted relationship helped discover a further relationship. Record that dependency and rerun without it.

**The key research object is a chain of verified dependence.** A proposed R₁ helps discover R₂, and R₂ helps solve a previously unseen problem. A provenance link says R₁ was used. A matched intervention removing or replacing R₁ tests whether it made a difference. Neither establishes that no other route exists.

## 4. What the earlier ideas contribute

- **RAD.** Potentiation and negation are mutually defining influences on one evolving process. A learned constraint can remove invalid routes while making a valid route easier to discover. Releasing an unjustified restraint can reopen a route. Avoid assigning one participant to each role or reducing RAD to sequential generation and filtering. Q is the enacted resolution in the original framework. Equating it universally with a commutator would be an extra claim.
- **Likely and Allowed.** Preserve the distinction between what is predicted and what is admissible. An action can be improbable and valid, frequent and invalid, or absent from experience and still untested. A learned applicability estimate is fallible.
- **Possibility expansion.** Track what becomes reachable, by what means, at what cost and relative to which starting representation. Count lost capabilities alongside gains.
- **Memory Forest and Pzy.** Proposed division of labor: the forest retains evidence, provenance, versions and retrieval cues. Pzy could represent and execute typed relationships and their tests. Keep compact, frequently used rules accessible and preserve the evidence needed to reconstruct or contest them. Verify actual implementation before claiming these capabilities exist.
- **The dyad and ExoSuit.** A human and an AI can each change what the other considers next. A persistent artifact can carry that change across sessions. This motivates a longitudinal study of how ideas develop. The computational hypothesis must also be testable without relying on a particular human or conversation archive.

Neither the entire stack nor a new runtime is required for the first test. Start with a small implementation whose behavior can be inspected exhaustively.

## 5. Two mathematical boundaries

### Order dependence is a clue

For compatible linear operators, [A,B] = AB − BA. A nonzero commutator detects a difference between orders. It does not tell us whether either result is useful. With discrete, partial or stochastic operations, compare feasibility and outcomes under the two orders from the same initial state. Subtraction may not even be defined. Call this an order comparison unless a genuine algebraic structure has been specified.

If A and B independently supply two prerequisites, both orders may produce the same state while neither operation alone achieves the goal. A detector based only on order would miss that productive relationship. Conversely, two operations can overwrite each other in different ways and both fail. Test both cases.

Adding a bracket already in the Lie algebra generated by A and B cannot enlarge that algebra. Giving the bracket a cheap executable implementation may change practical reachability. State exactly which claim is supported.

### A precise reason to change the representation

Suppose φ(h₁) = φ(h₂), but the nonempty admissible action sets K(h₁) and K(h₂) are disjoint. A deterministic policy using only φ must choose the same action for both. That action fails on at least one history. With equally probable histories, even a randomized policy using only φ succeeds at most half the time, since its probability masses on the two disjoint sets sum to at most one.

This bound assumes an immediate mandatory decision without extra observation or external memory. If the relevant difference exists in retained history, a refinement can recover it. If it was never observed, memory alone cannot supply it. The system needs an informative observation, an allowed probe or an honest expression of uncertainty.

This is a local impossibility result. It says nothing about whether our proposed system can find the right refinement efficiently.

## 6. What would convince us?

Start with small worlds where every legal transition and shortest solution can be checked independently. Compare outcome replay, procedure reuse, a strong planner or learned dynamics model, conditional relationship reuse and a variant that can propose new discovery methods. Charge learning, storage, retrieval and testing. Change names, surface features and problem structure. Include plausible but false analogies and tasks that require the system to decline a transfer.

The critical experiment asks whether a retained relationship accelerates the acquisition of a different relationship which then helps on new tasks. Remove the first relationship, scramble its bindings, replace it with an equally sized irrelevant rule, and compare against direct learning with the same observations and budget. If the benefit disappears under fair comparison, report that. If a hand-coded planner already solves the task efficiently, treat it as a strong baseline.

## 7. Prior work and the outstanding claim

The following are starting points identified in the earlier discussion. They are neither an exhaustive review nor proof of novelty.

- [DreamCoder](https://arxiv.org/abs/2006.08381) learns reusable program abstractions and guides future search.
- [Counterexample-guided abstraction refinement for MDPs](https://arxiv.org/abs/0807.1173) addresses the revision of inadequate abstractions.
- [PowerPlay](https://pmc.ncbi.nlm.nih.gov/articles/PMC3675324/) connects problem invention with continuing solver development.
- [Hyperagents](https://arxiv.org/abs/2603.19461) investigates editable improvement mechanisms and cross-domain transfer.
- [MetaShare](https://arxiv.org/abs/2610.21887) studies reuse of mechanisms and failures across agent lineages.

Before claiming a contribution, compare directly with explanation-based learning, analogical structure mapping, relational reinforcement learning, action-model induction, causal representation learning, options, learned search heuristics, program synthesis and metareasoning. The combination of familiar ideas is a research direction. Priority requires a separate claim-by-claim review.

## 8. Where to resume

Open IMPLEMENTATION_PLAN.md and run the accompanying reference package. The initial exercise tests whether a small learner can infer which observable relation predicts when an ordering rule applies. The recursive claim remains open. The first serious research milestone is an intervention showing that a learned relationship helps acquire a second one, with independent evaluation and no privileged access to the hidden answer.

Preserve this distinction across threads. Discovering a useful answer, learning a reusable route to answers, and learning how to discover new routes are three different achievements.
