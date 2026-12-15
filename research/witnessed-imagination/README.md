# Witnessed Imagination v0.1
Research direction: Joshua Matthew Carter. Standalone, dependency-free executable prototype.

## Run
Use Node.js 18+ (no install step):
```sh
node test.js
node engine.js spring
node engine.js magnet
node engine.js empty
```

## What is implemented
- **Imagination:** The proposal channel can store arbitrary descriptions including out-of-model possibilities. Neither saying a hypothesis nor repeating it can mutate the observed ledger, score or confirmed state.
- **World prediction and decision:** The executable toy model predicts probe outcomes conditional on each modeled hypothesis. The decision rule ranks unused probes by expected information gain per cost, within the remaining budget. This is an information-seeking policy, not a full active-inference implementation.
- **Witnessed state:** The state keeps three separate things: raw observations, belief weights, and scoped exclusions or confirmation. A source-issued, per-world, single-use receipt is needed to append an observation. Indirect measurements update belief only. Only direct inspection in the closed simulated fixture can confirm a cause or exclude its alternatives. An unmodeled imagined possibility is neither scored nor certified false merely for being absent from the model.
- **Evidence:** Run the tests and the three fixtures. The spring and magnet both produce resistance, so the first probe distinguishes neither. A scan changes belief, and inspection confirms the fixture. The empty fixture takes a shorter path. The diagnostic numbers are simulated and are not Kaggle or empirical benchmark results.

## What this does not claim
The model, likelihood table, and trusted instrument are hand-specified. The scan channel in the assumed model allows noise; the demo fixtures return deterministic observations. Belief weights are not calibrated measurements of the real world. Receipt identity is an in-process capability boundary in this demo, not external sensor attestation or a sandbox for untrusted code. Arbitrary generated theories do not acquire simulated dynamics by being proposed. No trained language model, vision encoder, or diffusion sampler is included in this build.

## Next decisive experiment
Make two puzzle mechanisms visually indistinguishable until an informative intervention. Give a learned vision encoder and an action-conditioned diffusion proposer identical scene histories; make both write typed hypotheses, never observations. Compare a planner that trusts samples against this evidence-gated planner, using the same generator, actions and budget. Measure unsupported fact claims, correct next-test selection, and task success. A useful integration should improve test selection and reduce unsupported commitments without just refusing to act.
