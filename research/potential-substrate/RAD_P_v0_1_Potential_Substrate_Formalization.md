# RAD-P v0.1: A Potential-Substrate Formalization of Recursive Asymmetric Duality

**Research originator:** Joshua Matthew Carter  
**Technical formalization:** collaborative reconstruction, 8 November 2026  
**Status:** mathematically specified *research candidate*, executable finite-state reference, not peer reviewed, no established new physical law.  
**Scope:** possibility–admissibility duality, endogenous realization, optional verified safety supervision, and a clean connection to Survival State Mechanics (SSM).  
**Implementation:** `rad_p_core.py`; conformance suite `test_rad_p_core.py` (20 tests passed in development).  

> **Core proposition.** Potential is the common carrier of system capabilities and prospective transitions. Two co-present, mutually conditioning relational processes—potentiation **P** (possibility) and negation **N** (admissibility)—organize potential. Their shared, coupled state determines an enacted transition law **Q**. Each of P, N, and the derived Q admits two mathematically dual perspectives: a *forward distribution of potential* and a *backward valuation of possibilities or requirements*. These are different typed operations on the **same** underlying dynamics, not additional primitive actors.

## Abstract

This paper proposes RAD-P, a restricted mathematical candidate for the potential-first interpretation of Carter's Recursive Asymmetric Duality (RAD). The framework assumes a common carrier of potential, two co-present relational influence fields, and a realized transition kernel derived jointly from their interaction. The six historically described expressions—*possible potential*, *potential possibility*, *admissible potential*, *potential admissibility*, *realization potential*, and *potential realization*—receive an explicit **proposed operational interpretation** via the forward/adjoint actions of three kernels. P and N satisfy a coupled fixed-point equation, not a sequential generate-then-filter procedure. Q is obtained by a pointwise, normalized conjunction on the same potential edges. The finite model has a unique coupled influence state under a contraction hypothesis, an exact reciprocity sensitivity identity, typed adjoint identities, mass preservation in a deliberately normalized reference chart, and a conditional robust-safety result without requiring GHOST. These are standard mathematical consequences of the chosen construction, **not evidence of a new universal law**. The framework admits concrete null cases and counterexamples and exports a deliberately narrow interface for canonical SSM, whose policy-indexed survival semantics remain independent of RAD's dynamic gains and probabilities.

## 1. What the theory claims—and what it does not

### 1.1 Author-specified conceptual commitments

1. **Potential is the substrate.** Potential is the medium/state space and the domain in which opportunity, viability and realization have meaning. In this finite reference it is represented by a space of potential modes together with a positive measure. The measure is *not* automatically conserved physical energy, probability of truth, utility, or mass density.
2. **P and N are inseparable relational roles**, not two rival agents, fixed opposing numeric forces, or a sequential generator and veto. P pertains to **possibility**; N pertains to **admissibility**. They jointly condition one evolving system.
3. **Each has a dual expression.** P: *possible potential* and *potential possibility*. N: *admissible potential* and *potential admissibility*. The emergent Q: *realization potential* and *potential realization*. The word order matters.
4. **Q is emergent**, not an independent third primitive; it denotes the enacted consequence or realized law of the P/N interaction.
5. The optional historical fourfold \(P_P,P_N,N_P,N_N\), the scale tower and particular expansion/contraction metaphors **do not have to appear as mandatory subcomponents** of a valid RAD implementation. Recursive updating is natural but an imposed four-operator API is not.
6. **GHOST arrest and Genesis recovery are supervisory options** for an implemented controller. A system that has a valid intrinsic safety guarantee need not invoke them. Conversely, their availability does not create a guarantee without verifiable model, disturbance and fallback assumptions.
7. Original reaction–diffusion simulations and experiments involving physical expansion/contraction, rupture/homogenization, anchors and emergent gravity are relevant **historical test cases**, not the definitions of possibility and admissibility. The original reported 10,000 successful runs have not been reproduced by this paper.

### 1.2 What is new here

**New in this reconstruction:** the potential-first typed model and a concrete attempt to instantiate all six paired expressions in a *single* shared dynamical object. This is an engineering/theory design choice, **not an established historical meaning of Carter's wording**. The owner-specified words are canonical; the forward/adjoint interpretation is a proposed formalization and may be revised without changing those words.

**Not claimed:** that the construction is mathematically unprecedented; that all phenomena are dual; that it derives gravity, quantum mechanics, cognition, AGI, or thermodynamics; that it guarantees stability for arbitrary plants; that the first 20 tests demonstrate superiority, novelty or physical truth.

## 2. Potential as the typed substrate

Work on a finite carrier \(V=\{1,\ldots,m\}\) of *potential modes*. A mode can mean a future state, reachable configuration, representational capability, resource state, or task continuation, provided one interpretation is fixed for a given experiment. Let

\[
\phi_t\in\mathcal M_+(V)=\mathbb R_{\ge0}^{m}
\tag{2.1}
\]

be the potential measure. The normalized reference uses \(\lVert\phi_t\rVert_1=1\). **This normalization is only a mathematical chart for the executable prototype, not a metaphysical conservation law.** Physical and computational generalizations may have external sources, sinks and nonconservative gain.

Let \(E_t\subseteq V\times V\) be a structural reachability relation encoded by \(R_t(i,j)\ge 0\), with \(R_t(i,j)>0\) precisely when the potential move is represented in the chart. Structural reachability is not synonymous with predicted nonzero probability, certification or safety.

Let \(C_t(i,j)\in\{\mathrm A,\mathrm X,\mathrm U\}\) record whether the operational transition is independently certified executable, certified excluded, or unresolved. A/X must come from an appropriate receipt. In the prototype, \(c_t(i,j)=1\) **only if A is independently certified**; otherwise \(c_t(i,j)=0\) for execution. Unknown potential remains present in the research/semantic substrate; it is not silently executed.

A user may supply a separate certified transition relation \(B_t(i)\) for robust control. For non-safety-critical exploration, the certification requirement may be changed in a **declared experiment mode**, but the resulting system must not carry the robust-safety claim.

## 3. Two co-present processes on the same potential

For the finite chart, let \(A,B\in\mathbb R^{m\times m}\) be *distinct* contextual maps that read the same potential \(\phi_t\). These are ordinary numerical parameters, not universal constants. Let \(p_t,n_t\in(-1,1)^m\) denote P- and N-role influence coordinates, and choose relational gains \(c,d\in\mathbb R\):

\[
\boxed{\begin{aligned}
p_t &= \tanh(A\phi_t+c\,n_t),\\
n_t &= \tanh(B\phi_t+d\,p_t).
\end{aligned}}
\tag{3.1}
\]

Tanh acts componentwise. The variables on the right are the **same-time** variables in a coupled fixed point, not outputs of successive agent calls. At every time step there is one potential state, one paired influence state, and one realized update. Both signed and unsigned interpretations of influence are possible; \(n_t\) is **not** defined to be the negative of \(p_t\). The signs of \(c,d,A,B\) are experimental design choices, not a universal claim that P and N are numerically opposed.

A practical solver may use a synchronous Jacobi iteration from a common previous pair:

\[
p^{(k+1)}=\tanh(A\phi_t+c n^{(k)}),\qquad
n^{(k+1)}=\tanh(B\phi_t+d p^{(k)}).
\tag{3.2}
\]

This internal numerical iteration is a way to solve a simultaneous relation; it does **not** ontologically make P first and N second. It may be implemented as a fused solver or implicit system instead.

**Theorem 3.1 (existence and uniqueness).** If \(\max(|c|,|d|)<1\), the map in (3.2) is a contraction in the product max norm; consequently it admits exactly one fixed point for each finite \(\phi_t\), and the synchronous solver converges from every starting pair.

**Proof.** The scalar tanh function is 1-Lipschitz. Therefore \(\|p'-\tilde p'\|_\infty\le |c|\|n-\tilde n\|_\infty\) and \(\|n'-\tilde n'\|_\infty\le|d|\|p-\tilde p\|_\infty\). The joint map has Lipschitz constant at most \(\max(|c|,|d|)<1\). Apply Banach's fixed-point theorem on the complete ambient finite Euclidean space. □

### 3.1 A measurable criterion for reciprocal influence

For one coordinate, denote \(a=(A\phi)_j\), \(b=(B\phi)_j\), \(\sigma_p=1-p_j^2\) and \(\sigma_n=1-n_j^2\). Implicit differentiation of (3.1) gives

\[
\boxed{\frac{\partial p_j}{\partial b}=\frac{c\,\sigma_p\sigma_n}{1-cd\sigma_p\sigma_n},\qquad
\frac{\partial n_j}{\partial a}=\frac{d\,\sigma_p\sigma_n}{1-cd\sigma_p\sigma_n}.}
\tag{3.3}
\]

**Proof.** Linearize the two equations: \(dp=\sigma_p(da+c\,dn)\) and \(dn=\sigma_n(db+d\,dp)\). Eliminate the other differential; contraction makes the denominator strictly positive for \(|cd|<1\). □

Equation (3.3) is a *testable cross-conditioning identity*. In this chart, if \(c,d\ne0\) and both variables are finite, both cross-derivatives are nonzero. If either coupling vanishes, one directed influence vanishes. This result follows from known implicit-function calculus and tanh derivatives; it is not a novel theorem of nature. **Its scientific usefulness is that the proposed mathematical realization can fail a controlled intervention test.**

**Null case:** \(c=d=0\) gives separate P/N response channels, so this system does **not** satisfy the strict reciprocal criterion. It may still evolve successfully; an absent reciprocal channel must not be retroactively declared hidden or emergent.

## 4. Deriving Q from the actual paired state

Define unnormalized **P** and **N** action weights on the same potential edges:

\[
M_P(i,j)=R_t(i,j)e^{p_t(j)},\qquad
M_N(i,j)=c_t(i,j)e^{n_t(j)}.
\tag{4.1}
\]

\(M_P\) expresses reachable potential under the P-role state. \(M_N\) expresses certified admissible potential weighted by an adaptive N-role influence. The N field is **not merely a static filter**: by (3.1) its value changes with the same potential and with P, and it changes realized relative weights even when all certificates stay fixed. The hard certificate mask and the adaptive admissibility influence must not be confused.

Now take a **pointwise conjunction**, not sequential matrix composition:

\[
\boxed{K_Q(i,j)=\frac{M_P(i,j)M_N(i,j)}{\sum_{k\in V}M_P(i,k)M_N(i,k)}.}
\tag{4.2}
\]

Require the denominator to be strictly positive for each active source mode. If it is zero, return `NO_CERTIFIED_SUCCESSOR`—do **not** silently reclassify an unknown future as safe. The product treats the two influences concurrently on the same arc. Q is **not a third independently chosen matrix**. The fixed-point feedback means each factor in (4.2) is already conditioned by the other.

Let the **joint realization flux** be \(J_t(i,j)=\phi_t(i)K_Q(i,j)\). The potential state is updated by its realized transport:

\[
\boxed{\phi_{t+1}(j)=\sum_iJ_t(i,j)=(K_Q)_\*\phi_t(j).}
\tag{4.3}
\]

For an actual environment, \(K_Q\) may be a decision/attempt kernel while the environment has a distinct uncertain transition kernel \(T\). The **real** state update is then governed by the composed law \(K_QT\); when measuring safety, the certification must apply to the real plant/disturbance support, not merely to the selected action. The minimal example deliberately identifies its modeled transition with the enacted potential transport and does not claim external-world agreement.

**Theorem 4.1 (conditional normalized evolution).** If every active row has at least one certified structurally reachable successor and \(\phi_t\in\Delta(V)\), then \(K_Q\) is a row-stochastic nonnegative kernel, and \(\phi_{t+1}\in\Delta(V)\).

**Proof.** Each numerator in (4.2) is nonnegative and the row denominator is strictly positive; normalization makes the row sum one. Substituting into (4.3) preserves nonnegative mass and gives \(\sum_j\phi_{t+1}(j)=\sum_i\phi_t(i)\sum_jK_Q(i,j)=1\). □

**Necessary warning:** preserving normalized mass is **not** preserving diversity, structure, functional non-stagnation, bounded physical energy or stability against arbitrary disturbances. A two-state kernel with identical rows maps both pure states to the same homogeneous mixture in a single step; the test suite includes that counterexample.

## 5. The dual state of each aspect: a precise proposed interpretation

This section is a **candidate mathematical interpretation of the exact six author-specified terms**. It is not presented as a recovered historical definition, and it must not be merged with the separate optional fourfold \(P_P,P_N,N_P,N_N\).

There are two different spaces: *potential measures* \(\mu\in\mathcal M_+(V)\), and *future test/valuation functions* \(f:V\to\mathbb R\). For **any** nonnegative kernel \(M\), define its forward action and its adjoint backward action:

\[
M_\*\mu(j)=\sum_i\mu(i)M(i,j),\qquad M^\*f(i)=\sum_j M(i,j)f(j).
\tag{5.1}
\]

Then the standard adjoint pairing identity holds:

\[
\boxed{\langle M_\*\mu,f\rangle=\langle\mu,M^\*f\rangle.}
\tag{5.2}
\]

These operations are not identical or interchangeable. The first transports **the available potential**; the second pulls back **the prospective value/condition of a possible future**. This provides an experimentally usable meaning of *X potential* versus *potential X* as two orientations of one relation rather than two extra operators.

| Aspect | **X potential**: forward influence on potential | **Potential X**: backward influence on future conditions |
|---|---|---|
| P: possibility | **Possible potential:** \((M_P)_\*\phi_t\) | **Potential possibility:** \((M_P)^\* f\) |
| N: admissibility | **Admissible potential:** \((M_N)_\*\phi_t\) | **Potential admissibility:** \((M_N)^\* f\) |
| Q: realization | **Realization potential:** \((K_Q)_\*\phi_t\) | **Potential realization:** \((K_Q)^\* f\) |

For indicator \(f=\mathbf1_W\), the backward N expression evaluates the weighted availability of reaching a declared set \(W\) by certified arcs. A high value is **not itself a new safety certificate**. In particular, whether an entire future trace is SSM-admissible may not follow from any one-step value in this table.

**Theorem 5.1 (all three duality identities).** Equation (5.2) holds separately for \(M_P\), \(M_N\), and \(K_Q\).

**Proof.** Expand the two finite sums and interchange summation order. □

**What this establishes:** every P/N/Q kernel has a well-typed dual orientation; Q's orientation is **derived** since \(K_Q\) is derived. **What it does not establish:** that the author's informal distinction between possible potential and potential possibility is uniquely determined by adjoint theory; many unrelated kernels also possess adjoints. A successful RAD-specific experiment must test the reciprocal fixed-point and Q-law structure *in addition* to the adjoint identities.

## 6. GHOST/Genesis: conditionally optional safety supervision

The safety question must be split into three separate claims:

1. **Intrinsic admissibility enforcement:** Q never assigns positive mass to an uncertified arc in the finite reference. This is a property of the construction, not evidence that certification is correct.
2. **Robust controlled invariance:** if the certified arcs *actually* preserve a declared invariant safe set \(\mathcal K\) for the real plant under all specified disturbances, safety follows by induction.
3. **Runtime supervision:** GHOST may arrest an unsafe update or transfer to a separately verified fallback; Genesis may safely re-engage or reinitialize *when it can prove a reachable continuation*. Neither may simply freeze/restart a real physical plant if freezing/restarting itself is unsafe.

**Theorem 6.1 (supervisor-free conditional safety).** Suppose \(x_0\in\mathcal K\), the real transition system is \(x_{t+1}=F(x_t,a_t,w_t)\), \(w_t\in W\), and every action in the support of the enacted Q policy satisfies \(F(x_t,a_t,w)\in\mathcal K\) for every \(w\in W\), at every visited \(x_t\in\mathcal K\). Then all finite-time states remain in \(\mathcal K\), whether or not a GHOST supervisor is present.

**Proof.** The initial state is in \(\mathcal K\); each selected action obeys the robust one-step invariant condition; apply induction. □

This is classical robust controlled-invariance logic, **not a new guarantee obtained from the word duality**. In particular, if no verified safe action exists, the code must stop issuing purportedly certified transitions and invoke a separately justified fallback if one exists. A forecast is not a proof of recoverability. If the model is inaccurate or a disturbance exceeds \(W\), this theorem does not apply. Some physical plants cannot be arrested without damage, and no abstract controller can guarantee rescue from an unrecoverable state.

**Proposed optional GHOST/Genesis interface:**

- `observe`: check verified safety margin, model uncertainty, certificate expiry and evidence lineage.
- `arrest`: if a verified arrest action exists, switch to it; otherwise report `ARREST_NOT_CERTIFIED` rather than claim freezing is always possible.
- `genesis`: only return from supervisory mode once a certifiable invariant/recovery continuation exists, with hysteresis or dwell conditions where required.
- `resume`: restore the ordinary reciprocal potential dynamics without rewriting SSM truth claims or misattributing the earlier work.

An empirical outcome where the intrinsic mechanism suffices on a given testbed is expected to **reduce supervisory triggers**, not automatically make the supervisor mandatory or universally dispensable.

## 7. Survival State Mechanics remains the authoritative semantic layer

SSM is not redefined by this manuscript. For declared constraint rules \(\mathcal C\), history \(h\), policy \(\pi\), and possible complete continuation \(\omega\), retain the owner-established definition

\[
A_{\mathcal C}(h,\pi,\omega)\in\{0,1\},\qquad
\mu_\kappa(h,\pi)=\{\omega\in\Omega(h,\pi):A_{\mathcal C}(h,\pi,\omega)=1\}.
\tag{7.1}
\]

The exact policy-indexed morph is not replaced by a P score, N score, Q probability, or one-step execution mask. SSM equivalence is based on survival morph equality under the declared policy/continuation alignment. A computable finite \(\kappa\)-machine additionally requires the appropriate right-congruence/transition consistency proof.

**RAD-P exports to canonical SSM:** a potential-state identifier, versioned reachable continuation relation, declared action/transition types, Q attempt/outcome law and evidence for independently certified support. **SSM exports to RAD-P:** typed admissibility queries and independently verified certificates with semantic epoch and scope. An unresolved future stays U even when RAD assigns it high forward potential; a predicted probability of zero is not a proof of impossibility.

Memory compression or state abstraction must preserve the declared semantic morph *and* any additional RAD closed-loop quantities that decisions depend upon. A quotient that preserves κ but changes the enacted policy or budget state is not exact closed-loop compression. Hashes prove byte identity, not semantic truth.

## 8. What the experiment actually tests

`rad_p_core.py` implements equations (3.1)–(4.3), the forward/backward dual actions, and the finite scalar cross-sensitivity identity. `test_rad_p_core.py` contains **20** deterministic tests (including 200 seeded randomized adjoint checks inside a test). They check:

1. simultaneous fixed-point consistency; nonzero P/N channels; effective cross-conditioning;
2. analytic versus finite-difference cross-sensitivities and a zero-coupling null;
3. distinct forward/backward typed views and exact adjoint identities for P, N and derived Q;
4. derived Q construction, stochastic row normalization, nonnegative potential propagation;
5. certified-support exclusion of unsupported actions and explicit refusal when no certified successor exists;
6. robustness of normalized capacity bookkeeping under repeated transitions;
7. explicit counterexamples: normalization does not imply structural persistence; turning cross-conditioning off does not **universally** force rupture/collapse; and ill-typed input is rejected.

These are **software conformance tests**, not historical 10,000-run reproduction, real-world control certification, new-physics evidence or performance benchmarks. The model is a starting benchmarkable chart, not an unchallengeable description of reality.

### 8.1 Prospective empirical tests necessary before a stronger RAD claim

**E1 — Reciprocity versus coupled baselines.** Compare the joint fixed-point variant against \(c=0\), \(d=0\), and \(c=d=0\) and conventional mutual-feedback controllers, with matched tuning, compute, safe support and disturbances. Predeclare a nonzero performance gain or reject superiority.

**E2 — Robust intrinsic safety versus supervisor reliance.** Hold plant, disturbance support and certificate scope fixed; compare GHOST off/on, no certified support, incorrect supports, delayed state, measurement noise, and unreachable recovery. Measure *actual safety failures*, not just controller assertions.

**E3 — Reaction–diffusion bridge.** Declare a controlled Gray–Scott/other reaction–diffusion model and derive an explicit map from potential modes into concentrations and reaction terms, including units, boundary conditions, discretization and a control comparison. A qualitative resemblance to gravity or stellar dynamics is not a physical derivation.

**E4 — Six dual orientations.** Demonstrate predictive utility of both forward and backward probes on held-out, concrete task families. Compare against standard adjoint/backward dynamic programming methods to isolate whether the RAD organization adds anything.

**E5 — SSM coupling fidelity.** Show that RAD's learned scores never erase a possible-but-zero-probability continuation, never convert U into A, and preserve κ queries across allowed state compression and semantic revisions.

**E6 — Historical provenance.** Recover exact DualityEngine and OmniPDE code, the original diffusion/reaction experiments, single/both-anchor ablations and full run receipts (seed counts, initializations, failure detectors, code hash and date). Do not recycle later summaries as if they were primary logs.

## 9. Failure conditions that count against the proposal

- The model's alleged two-way influence disappears under nonzero declared coupling, or finite-difference experiments disagree with (3.3) in its claimed numerical regime.
- The proposed Q kernel disagrees with the recorded realized choice law on a fixed known finite testbed beyond a preregistered tolerance.
- With a verified robust-safe support and within the declared disturbance assumptions, an actual transition leaves the invariant set: either the certificate or the implementation is wrong.
- An SSM-hard admissibility assertion is inferred from probability, nonzero N gain, or unknown state without independent evidence.
- RAD-P does not outperform simpler reciprocal control schemes on preregistered tasks when evaluation accounts for tuning, compute and safety-validation overhead. Then the scientific **advantage claim** fails, even if the conformance math stays true.
- The operational interpretation of the six word-order dualities fails to capture the author's intended distinctions. Then **the formalization must change**; the owner's conceptual wording must not be silently rewritten to fit an attractive theorem.

## 10. Examiner disposition and handoff

| Item | Current state | Reason |
|---|---|---|
| Potential-as-substrate core | **Implemented, finite chart** | Typed carrier and potential measure |
| Genuine reciprocal P/N influence | **Conditional theorem + executable** | Simultaneous fixed point; measurable cross derivatives |
| Q emergent from P/N | **Implemented, chart-relative** | Product-conjunction normalization, not an independently supplied kernel |
| Six dual expressions | **Precisely proposed, not author-validated** | Forward/adjoint action may not be the unique intended semantics |
| Universal stabilization | **Not established** | Requires system-specific invariance and disturbance contract |
| GHOST as mandatory | **Rejected** | Optional where intrinsic safety is certified; required when independently necessary for a deployment |
| SSM compatibility | **Formal interface, not integrated code** | Canonical SSM remains semantically independent |
| Historical 10,000 runs | **Not independently reproduced here** | Forensic recovery delegated, not a blocker for this build |
| Mathematics newly invented | **Not claimed** | Fixed-point, adjoint and robust-invariance tools have extensive prior art |
| Physical unification | **Not established** | Needs quantitative predictions and empirical comparison |

**Decision:** This is a mathematically coherent *candidate instantiation* of a potential-first RAD core. It is suitable as a precise research baseline and a proposed interface to a subsequent canonical SSM implementation. It is **not yet** an examiner-ready proof of a new law, universal agent architecture, or emergent gravity. The next milestone is to replace historical analogy with controlled evidence and to adjudicate whether the six dual word-order expressions are adequately captured by forward/adjoint mechanics.

---

### Executable commands

```bash
python3 rad_p_core.py
python3 -m unittest -v test_rad_p_core.py
```

**Reproducibility:** Python standard library only, no network, no GPU, no external dependencies. Include this manuscript, code and tests unchanged in an immutable release manifest if submitted.
