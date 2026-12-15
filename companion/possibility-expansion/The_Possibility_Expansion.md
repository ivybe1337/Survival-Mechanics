---
title: "The Possibility Expansion"
subtitle: "The Evolution of Admissible Futures and the Necessity of Prediction"
author: "Joshua Matthew Carter, Independent researcher"
date: "Version 0.2 — research revision candidate, 13 December 2026"
---


## Release verification status — 14 December 2026

The December 14 migration targets Lean 4.36.0 and matching Mathlib. The expansion–drift–multi-regime dependency chain compiled in 6,381 Lake jobs and 96 theorem declarations (including generated auxiliaries) passed the standard-axiom audit. These are not full-repository counts; the whole-library audit of 15 December 2026 (859 declarations, 455 stated theorems and lemmas, standard axioms only) is recorded in lean/README.md. The new mandatory-feasibility and supermodularity results have displayed mathematical proofs; independently regenerated R9 and R10 receipts are included. The complete kernel-coverage boundary is recorded in the release verification ledger. A finite check is not a general theorem proof.

# Abstract

Knowing what is likely is not knowing what is allowed. But knowing what is allowed does not settle a more primitive question: when is knowing what is likely necessary? In *Likely and Allowed* [1], I separated the predictive state of a stochastic process from the residual state of a declared admissibility rule and characterized their joint reporting state. Here I study the evolution of the domain on which such predictions are made. Under identical governing conditions, possibility and admissibility are the same predicate; their distinction is operational and boundary-relative, not an assertion of two independent kinds of existence. I distinguish the space of feasible continuations, a nonnegative weighting on that space, and its normalized probability law. I prove exact criteria for probability-independent resolution of objectives, a sharp linear information requirement for expected-value reports, and a displacement identity for probability laws induced by changing feasible domains under a common reference measure. The latter separates expansion, contraction, and replacement and extends the signed asymmetry coordinate of Recursive Asymmetric Duality beyond pure conditioning. I give a sharp minimax bound for forecasting newly admitted outcomes when their total mass is known but their allocation is not. Finally, I formalize the feedback from possibility through probability-dependent selection to subsequent possibility, distinguish refinement of knowledge from changes in reachable states, and demonstrate an explicit obstruction to self-consistent admissibility. A two-boundary construction identifies the exact conditions under which future constraints can resolve present possibilities without predicting a realized future. An interval-valued expansion mass admits an exact minimax hedge, and the revised main paper supplies a complementary certified-feasibility optimization based on a corrected antichain width. These results motivate a research program in selective prediction; they do not establish physical retrocausality, a new law of conservation, or an empirical advantage for a cognitive architecture.

**Keywords:** possibility; admissibility; predictive necessity; residual state; support dynamics; computational mechanics; conditional probability; reflexive prediction; Recursive Asymmetric Duality.

# 1. Introduction

A program can have a correct result before anyone knows which execution path will produce it. A controller can be certain that every permitted trajectory remains safe without knowing the probability of each trajectory. A proof can settle a question without forecasting the order in which its consequences will be discovered. In each case, something about the future is resolved while the future itself remains undetermined.

The distinction matters because the effort needed to resolve a question is not necessarily the effort needed to predict a process. If an objective is constant over every feasible future, distinguishing those futures supplies information that is irrelevant to that objective. If a choice depends on how probability is distributed among the futures, a probability law becomes relevant again. Between these extremes there are tasks that require only a small number of probability comparisons.

In *Likely and Allowed* [1], I began with a stochastic process and a separately declared rule. A history has a predictive state $\varepsilon$, fixing its conditional future law, and a residual state $\kappa$, fixing its admitted continuation language. The pair $J=(\varepsilon,\kappa)$ determines ordinary and survival-conditioned forecasts. Under full support, the ordinary forecast together with the survival reports identifies the pair, subject to the paper's precise scope. This is a result about the state required for a specified reporting task.

This companion asks a different set of questions. What determines the domain on which prediction is performed? When does a constraint merely remove candidates from consideration, and when does its enforcement alter the system so that new candidates become reachable? How much predictive information is required once the objective and the feasible domain have been specified? What happens when the prediction influences the boundary that constrains its own realization?

The distinction between possibility and admissibility requires care. An event possible under exactly the same conditions and semantics that define admissibility is admissible under those conditions. There is no universal logical separation to prove. In the earlier paper, the residual rule was separate from the process law. A word can satisfy that rule without being generated by the process. The separation there is between a specified rule and a specified probability law, not between two absolute notions of possibility.

I retain that separation. I add a temporal distinction: the domain from which a system can proceed, the weighting of that domain, the criterion by which a continuation is selected or certified, and the domain made reachable by that continuation. The same predicate can play different roles at different stages without becoming two predicates.

The resulting proposal is called the *possibility expansion*. Expansion does not mean that all possibilities increase monotonically. It denotes the emergence of newly reachable or newly considered configurations relative to a specified reference domain. Some possibilities disappear, some persist, and others emerge. Pure acquisition of sound information about a fixed world is different: it can only refine a fixed set of hypotheses.

## 1.1. Contributions and boundaries

The results in this draft are finite-state statements with elementary proofs. The main contributions are the formulation of an objective-relative predictive requirement (Section 3), a common-reference support displacement calculus with a sharp minimax expansion bound (Sections 4–5), and a precise separation of temporal support evolution from epistemic refinement, including a reflexive consistency obstruction (Sections 6–7). Section 8 connects these results to two-boundary inference. Section 9 situates the proposal in Survival Mechanics and identifies a restricted computational hypothesis. Section 10 separates the geometric research program from the established mathematics.

The classical ingredients are not claimed as inventions. The state-equivalence construction, support reachability, total variation, minimax geometry, conditioning, strong planning, and forward–backward inference all have substantial prior literature. The particular formulations and proofs here are offered for independent review; publication priority is not established. No theorem below depends on the proposed Klein-bottle architecture, and no learned-model results are reported.

# 2. Possibility, weight, probability and admissibility

## 2.1. Finite carrier and relative semantics

Let $X$ be a nonempty finite carrier of candidate configurations or complete trajectories. A condition $C$ is represented by a predicate $c:X\to\{0,1\}$. Its feasible domain is

$$S_C=\{x\in X:c(x)=1\}.$$

The choice of carrier is part of the model. When $X$ denotes configurations, equality of configurations need not imply equality of histories. When $X$ denotes histories or trajectories, it may carry the information required to evaluate a history-dependent condition.

**Definition 2.1 (relative possibility and admissibility).** An element $x$ is possible relative to $C$ if $x\in S_C$. It is admissible relative to $C$ if it satisfies $c$. If admissibility uses a further rule $v$, the effective admissible domain is $A=S_C\cap\{x:v(x)=1\}$.

**Proposition 2.2 (same-condition equivalence).** Possibility and admissibility relative to the same predicate coincide. If the additional rule $v$ is used, $A\subseteq S_C$, with strict inclusion if and only if some $x$ satisfies $c(x)=1$ and $v(x)=0$.

*Proof.* Both same-condition predicates are membership in $S_C$. The additional condition forms an intersection. The intersection is strict precisely when an element of $S_C$ is missing. $\square$

There is no inference from a rule violation to a physical impossibility unless the rule belongs to the physical model. A prohibited maneuver may still be physically executable. The objective can exclude it from a controller's action space without removing it from the universe of physically reachable events.

## 2.2. Potential as a weighting, not a probability

Let $w:X\to[0,\infty)$ be a nonnegative reference weighting, with $w(S)=\sum_{x\in S}w(x)$. For a set $S$ satisfying $w(S)>0$, define

$$\mu_S(x)=\frac{\mathbf 1_S(x)w(x)}{w(S)}. \tag{1}$$

I use *potential weight* to denote $w$, not a separately established physical substance. Equation (1) supplies a normalization of available weight. Possibility is a membership relation; probability is an additive normalized measure; potential weight is an unnormalized representation used to construct that measure.

The possible domain alone does not determine the probability law. For two candidates, $(1,1)$ and $(1,9)$ both define strictly positive weights on the same domain but yield different probabilities. Conversely, multiplying all weights by a positive scalar leaves the law unchanged. Any claim of absolute potential, its conservation or its transfer therefore requires information independent of normalized probabilities.

When $w(x)>0$ for every $x\in S$, the finite probability law identifies $S$ as its support. I do not claim that possibility and probability are universally informationally independent. If zero weight is allowed on a feasible candidate, the domain can be strictly larger than the positive-probability support. In continuous models, zero probability of an individual point is not a valid test of impossibility. The results below are explicitly finite.

## 2.3. Unknown is not impossible

Let $E^+$ be a set of candidates certified possible and $E^-$ a set certified impossible under the actual governing model. Sound certification means

$$E^+\subseteq S_C\subseteq X\setminus E^-.$$

The unresolved region is $X\setminus(E^+\cup E^-)$. A low probability assigned by an imperfect estimator does not place a candidate in $E^-$. Nor does failure to refute a candidate place it in $E^+$. A reasoning engine may preserve this distinction without assigning any probability at all.

A set of compatible probability laws is another legitimate object, familiar from imprecise probability [7]. It describes uncertainty about the law rather than assigning an arbitrary normalized weighting to the unresolved region. These distinctions become essential when determining whether prediction is needed.

# 3. The necessity of prediction is objective-relative

## 3.1. Resolving a property without identifying a future

Let $S\ne\varnothing$ be the set of feasible futures compatible with the available premises and let $g:S\to Y$ be the property to be resolved, with $Y$ an arbitrary output set.

**Theorem 3.1 (probability-free resolution).** A single answer to $g$ is correct for every feasible future if and only if $g(S)$ is a singleton.

*Proof.* If $g(S)=\{y\}$, the answer $y$ is correct regardless of which future occurs. If $g(S)$ contains two distinct values, no one answer can be correct for both associated futures. $\square$

The result is elementary but its quantifiers matter. It does not imply that finding or proving constancy of $g$ is computationally cheap. Nor does it imply that probability can identify a realization of an intrinsically stochastic process with certainty. If $g(S)$ is not a singleton, then further information, a set-valued answer, an estimate or an acceptance of uncertainty is needed for the specified task. That further information need not be probabilistic.

**Example 3.2.** Suppose the unknown integer $x$ satisfies $1\le x\le 6$, $x$ is even, and $x>3$. The remaining set is $\{4,6\}$. The property $g(x)=x\bmod2$ is resolved without identifying $x$. The property $g(x)=x$ is not. Adding the sound condition $x^2<25$ resolves both. No probability distribution has been required.

## 3.2. Optimal action without a unique probability law

Let $\mathcal A$ be a finite nonempty set of feasible actions, $\mathcal M$ a nonempty family of probability laws on $S$, and $u(a,x)$ a utility. Assume the laws refer to an exogenous uncertainty $x$, with action consequences already incorporated in $u$. In controlled systems use action-conditioned interventional laws and the appropriate common uncertainty model instead.

**Proposition 3.3 (uniform optimality).** There is a single action that is expected-utility optimal under every compatible law if and only if

$$\bigcap_{\mu\in\mathcal M}\arg\max_{a\in\mathcal A}\sum_{x\in S}\mu(x)u(a,x)\ne\varnothing.$$

When $\mathcal M$ contains every point mass on $S$, this is equivalent to the existence of an action that is pointwise optimal for every $x\in S$.

*Proof.* The first assertion is the definition of simultaneous optimality. For the second, evaluate optimality under the point mass at each $x$. Conversely, summing pointwise inequalities against any probability law preserves them. $\square$

If no common optimizer exists, identifying the entire law is still not necessary in general. A single expected-utility difference may determine the decision. Alternatively, a minimax or regret criterion may specify an action without selecting one law as true, but that changes the decision objective.

## 3.3. How much probability information is necessary?

For $|S|=n$, identify a law with a vector $p\in\Delta^{n-1}$. Let $G\in\mathbb R^{k\times n}$ contain $k$ real-valued objective functions as rows. The exact expected-value report is $Gp$. Let $H=\{v:\mathbf 1^\top v=0\}$ be the tangent space of the probability simplex.

**Theorem 3.4 (sharp linear predictive requirement).** Among linear statistics $Tp$ from which the full report $Gp$ can be recovered for every $p\in\Delta^{n-1}$, the minimum number of real coordinates is

$$r=\operatorname{rank}(G|_H). \tag{2}$$

This holds even if the decoder of $Tp$ is arbitrary and nonlinear. Recovery is possible if and only if $\ker(T)\cap H\subseteq\ker(G)$. If a smaller linear statistic is used, there are two strictly positive probability laws with identical statistics but different reports.

*Proof.* Suppose $v\in\ker(T)\cap H$ but $Gv\ne0$. For the uniform law $p_0$, choose $\eta>0$ small enough that $p_\pm=p_0\pm\eta v$ are strictly positive. They have equal $Tp$ but unequal $Gp$, so no decoder can recover both. Thus the kernel inclusion is necessary. If it holds, $G|_H$ factors through $T|_H$: define a linear map on its image by $Tv\mapsto Gv$, which is well-defined by the kernel inclusion. Taking $p=p_0+v$ gives an affine decoder for $Gp$. The inclusion implies $\operatorname{rank}(T|_H)\ge r$. Conversely, choose $r$ linear functionals spanning the row space of $G|_H$ and extend them to $\mathbb R^n$. Their values, together with the known normalization, determine $Gp$. This attains $r$. $\square$

**Corollary 3.5.** Zero predictive coordinates suffice for the entire expected-value report precisely when every row of $G$ is constant on $S$. For exact reporting of all pairwise expected-utility differences relative to a reference action $a_0$, replace the rows of $G$ by $u(a,\cdot)-u(a_0,\cdot)$.

This is a sharp linear information result for a *declared report*, not a lower bound for arbitrary real encodings, approximate decisions, adaptive queries or computation time. A state with few coordinates may still require expensive updates. A winner-only decision can require less information than the complete comparison report. This is why minimality must be tied to an output task, as in the preceding paper.

**Example 3.6.** Four outcomes are feasible. An objective reports the probability that the outcome is in $\{1,2\}$ and the probability that it is in $\{3,4\}$. The second number is one minus the first. Equation (2) gives $r=1$, not the three independent coordinates of a full probability law. An additional report distinguishing outcomes 1 and 2 may increase the rank. If the objective merely asks whether the outcome belongs to $S$ itself, $r=0$.

# 4. The calculus of changing possibility domains

The earlier distinction between likely and allowed treated the rule as a separate object. We now compare the probability laws induced when the feasible domain itself changes. Assume a *common, fixed reference weight* $w$ and two domains $S,T$ of positive weight. This hypothesis is essential: if the weighting changes as well, support changes alone cannot determine probability displacement.

Write

$$a=w(S\setminus T),\quad b=w(T\setminus S),\quad c=w(S\cap T),$$

so $s=w(S)=a+c$ and $t=w(T)=b+c$. The three terms quantify contraction, expansion and retained overlap, respectively. They do not imply a conserved transfer of physical potential.

**Theorem 4.1 (common-reference displacement).** Let $\mu_S$ and $\mu_T$ be defined by (1). Their total variation distance is

$$\boxed{d_{\mathrm{TV}}(\mu_S,\mu_T)=1-\frac{c}{\max(s,t)}=\frac{\max(a,b)}{c+\max(a,b)}.} \tag{3}$$

*Proof.* For discrete probability laws, $d_{\mathrm{TV}}(p,q)=1-\sum_x\min(p(x),q(x))$. Outside $S\cap T$, one density is zero. Inside the intersection, their minimum is $w(x)/\max(s,t)$. Summing gives (3). $\square$

**Corollary 4.2 (odds preservation).** For $x,y\in S\cap T$ of positive weight,

$$\frac{\mu_S(x)}{\mu_S(y)}=\frac{\mu_T(x)}{\mu_T(y)}.$$

On that common domain the individual probabilities are all multiplied by $s/t$. A change in relative odds among persisting positive-weight outcomes cannot arise from support replacement alone under a fixed reference weighting. This provides a direct diagnostic for a change in the weighting or failure of the common-reference model.

**Proposition 4.3 (directed relative entropy).** With natural logarithms, if $a=0$, then $D_{\mathrm{KL}}(\mu_S\Vert\mu_T)=\log(t/s)$. If $a>0$, that divergence is infinite. Symmetrically, $D_{\mathrm{KL}}(\mu_T\Vert\mu_S)=\log(s/t)$ when $b=0$, and is infinite otherwise.

*Proof.* Positive mass missing from the comparison law gives infinite relative entropy. If no positive mass is lost, the ratio of densities on the support of $\mu_S$ is the constant $t/s$, whose logarithm averages to the stated value. The reverse case exchanges the domains. $\square$

## 4.1. A signed asymmetry coordinate and its missing component

Let $U=S\cup T$ with weight $m=a+b+c>0$. Define the following two dimensionless coordinates on this transition:

$$\gamma=\frac{b-a}{m},\qquad \tau=\frac{a+b}{m}. \tag{4}$$

The first is signed net expansion relative to the union weight; the second is total replacement of weight relative to the union. These are new labels for this manuscript, not a redefinition of the canonical potentiation and negation variables of Recursive Asymmetric Duality (RAD). We have $0\le\tau\le1$ and $|\gamma|\le\tau$.

**Theorem 4.4 (signed change is insufficient).** Under the hypotheses of Theorem 4.1,

$$\boxed{d_{\mathrm{TV}}(\mu_S,\mu_T)=\frac{\tau+|\gamma|}{2-\tau+|\gamma|}.} \tag{5}$$

Neither net change in total weight nor $\gamma$ alone determines distribution displacement.

*Proof.* Dividing $a,b,c$ by $m$, obtain $a/m=(\tau-\gamma)/2$, $b/m=(\tau+\gamma)/2$, $c/m=1-\tau$. Substitute into (3). For insufficiency, let $w$ be unit weight on four points. With $S=T=\{1,2\}$, $\gamma=0$ and TV is zero. With $S=\{1,2\}$ and $T=\{3,4\}$, $\gamma=0$ and TV is one. Both have the same initial and final total weight. $\square$

Thus a scalar signed imbalance cannot distinguish persistence from symmetric replacement. This is not an objection to RAD's general use of an asymmetry index. It is a restriction on using a signed index as the sole statistic for evolving support. When the domain may both expand and contract, an overlap or turnover coordinate is additionally required.

## 4.2. Recovery of the RAD conditioning coordinate

For pure contraction $T\subseteq S$, specialize the RAD signed normalized difference to retained and excluded reference masses:

$$\mathcal P=w(T),\qquad \mathcal N=w(S\setminus T),\qquad
\delta=\frac{\mathcal P-\mathcal N}{\mathcal P+\mathcal N}. \tag{6}$$

This is a declared specialization, not a claim that the original RAD exertion measures always mean retained and excluded mass. With $r=w(T)/w(S)>0$, $r=(1+\delta)/2$. Conditioning on $T$ yields

$$\mu_T(x)=\frac{2\mathbf 1_T(x)\mu_S(x)}{1+\delta},$$

$$d_{\mathrm{TV}}(\mu_S,\mu_T)=\frac{1-\delta}{2},\qquad D_{\mathrm{KL}}(\mu_T\Vert\mu_S)=\log\frac{2}{1+\delta}. \tag{7}$$

These identities use the unregularized index. If the denominator in (6) includes a numerical regularizer $\epsilon$, replace $\delta$ in the identities by $\delta(1+\epsilon/w(S))$. The limit $\delta=-1$ has zero retained mass and an undefined conditioned law. No interpretation of a particular operating corridor as universally optimal follows. For expansion $S\subseteq T$, the corresponding new mass is $b/t$ and TV equals $b/t$. In (5), the contraction case has $\tau=-\gamma$ and expansion has $\tau=\gamma$.

## 4.3. Examples and limits

| Transition (unit weights) | $\gamma$ | $\tau$ | TV |
|:--|--:|--:|--:|
| $\{1,2\}\to\{1,2\}$ | 0 | 0 | 0 |
| $\{1,2\}\to\{1\}$ | $-1/2$ | $1/2$ | $1/2$ |
| $\{1,2\}\to\{1,2,3\}$ | $1/3$ | $1/3$ | $1/3$ |
| $\{1,2\}\to\{2,3\}$ | 0 | $2/3$ | $1/2$ |
| $\{1,2\}\to\{3,4\}$ | 0 | 1 | 1 |

When the reference weights vary, even $S=T$ can exhibit a probability displacement arbitrarily close to one, using two sharply opposed positive laws on two outcomes. Consequently (3)–(7) are a support-change calculus, not a universal bound on arbitrary changing probability laws. They can be applied sequentially by isolating a support change under one weighting and a subsequent reweighting under another; the triangle inequality then bounds the combined displacement, but equality is not guaranteed.

# 5. The irreducible uncertainty of expansion

Pure contraction under a known reference law requires no new relative weights: it renormalizes the surviving portion. Expansion is different when the weights of newly admitted candidates have not been established. Even exact knowledge of the old conditional law need not determine the expanded law.

Let $S$ and $B$ be disjoint nonempty sets, with $B$ the newly admitted domain and $T=S\cup B$. Assume a known probability law $p$ on $S$. Let $e\in[0,1]$ denote the total mass allocated to $B$ in the new law. Under the retained-odds hypothesis, the possible expanded laws have the form

$$q_\nu=(1-e)p+e\nu,\qquad \nu\in\Delta(B), \tag{8}$$

where $p$ and $\nu$ are extended by zero to $T$. If $e<1$, the conditional law on the surviving domain is $p$. The allocation of mass among the new possibilities remains unknown.

**Theorem 5.1 (sharp expansion uncertainty).** Let $k=|B|\ge1$. If $p$ and $e$ are known, but no further information about $\nu$ is available, then

$$\boxed{\inf_{\widehat q\in\Delta(T)}\sup_{\nu\in\Delta(B)}d_{\mathrm{TV}}(\widehat q,q_\nu)=e\left(1-\frac1k\right).} \tag{9}$$

One minimax forecast retains $(1-e)p$ on $S$ and allocates $e/k$ to each element of $B$. The infimum ranges over all probability laws on $T$, including forecasts that assign a different total mass to $B$.

*Proof.* For the upper bound choose the stated forecast. The common part on $S$ cancels, and the remaining distance is $e$ times the TV distance between the uniform law on $B$ and $\nu$. That distance is at most $1-1/k$, attained at every vertex of $\Delta(B)$.

For the lower bound let $\widehat q$ be arbitrary, with total mass $h=\widehat q(B)$. There is some $j\in B$ with $\widehat q(j)\le h/k$. Consider $q_j=(1-e)p+e\delta_j$. The overlap of $\widehat q$ with $q_j$ on $S$ is at most $\min(1-h,1-e)$, and their overlap on $B$ is at most $\min(h/k,e)$. Hence

$$d_{\mathrm{TV}}(\widehat q,q_j)\ge\max(h,e)-\min(h/k,e).$$

If $h\le e$, this is at least $e-h/k\ge e(1-1/k)$. If $h\ge e$, it is at least $h-h/k\ge e(1-1/k)$. The bounds agree. $\square$

The supremum is unchanged if only strictly positive allocations on $B$ are permitted: the vertices are limits of such allocations, and TV is continuous. When $e=0$ there is no probabilistic displacement from the new set. When $k=1$ and $e$ is known, there is no allocation uncertainty. For $k>1$ and $e>0$, knowing the identity and number of all new possibilities and their total mass still does not determine their relative likelihoods.

**Corollary 5.2 (uncertainty in a future property).** For any real-valued property $g$ on $T$, the range of its expected value over (8) is the interval

$$\left[(1-e)\mathbb E_p g+e\min_{x\in B}g(x),\ (1-e)\mathbb E_p g+e\max_{x\in B}g(x)\right].$$

Its width is $e(\max_B g-\min_B g)$. Thus the unknown allocation on the expansion domain is irrelevant to this report exactly when $e=0$ or $g$ is constant on $B$.

*Proof.* Every expectation under $\nu$ lies between the extreme values on $B$; convex mixtures of the corresponding point masses attain every intermediate value. $\square$

The result identifies when the appearance of unknown futures actually creates a new need for probabilistic inference. It depends not just on how many futures appear, but on how differently those futures contribute to the objective.

**Example 5.3.** Let $e=0.4$ and let four new outcomes be admitted. The worst-case minimax forecasting error is $0.3$ in total variation despite exact knowledge of the old conditional law and total new mass. If all four outcomes satisfy the same required safety property, however, the additional allocation uncertainty contributes zero width to that expected safety report. Forecast uncertainty and uncertainty about the objective are not the same.

Theorem 5.1 applies elementary simplex minimax geometry, related to the deletion bounds in [1]. Its contribution here is the expansion-specific formulation with a fixed retained conditional law and prescribed new mass. Priority over existing robust-probability results has not been established. If the retained-odds hypothesis fails or $e$ is itself unknown, the family (8) must be enlarged and the bound need not remain valid.


## 5.1. Uncertain total mass: sharp interval minimax extension

Suppose $p$ is a known law on a nonempty finite old domain $S$, and a disjoint new domain $B$ has $k\ge1$ points. The candidate laws are $(1-e)p$ on $S$ and $e\nu$ on $B$, with $0\le l\le e\le u\le1$ and arbitrary probability law $\nu$ on $B$. Under total variation loss, with unrestricted forecast laws on $S\cup B$, the exact minimax radius and an optimal new-domain mass are

$$R=\max\{u(1-1/k),(ku-l)/(k+1)\},\qquad h^*=\min\{u,k(u+l)/(k+1)\}.$$

Use $(1-h^*)p$ on $S$ and distribute $h^*/k$ to each new point. The transition between branches occurs at $u=kl$. To prove this, let any forecast have mass $h$ on $B$. At least one new point has mass at most $h/k$; taking $e=u$ and concentrating there gives loss at least $u-h/k$. Taking $e=l$ gives loss at least $h-l$ on event $B$. The maximum is at least their weighted average with weights $k/(k+1)$ and $1/(k+1)$, namely $(ku-l)/(k+1)$. At $e=u$ the fixed-mass lower bound is $u(1-1/k)$; alternatively, when $h\le u$ the singleton bound implies it, and when $h>u$ the overlap with a vertex target is at most $1-h+h/k$, so the loss is at least $h(1-1/k)\ge u(1-1/k)$. For the proposed forecast, overlap on $S$ is $1-\max(h,e)$, and on $B$ is at least $\min(h/k,e)$, by bounding each overlap term below by $\nu_i\min(h/k,e)$. Thus the loss is at most $\max(h,e)-\min(h/k,e)\le\max(h-l,u-h/k)$ for $0\le h\le u$. Substituting $h=h^*$ yields the lower bound exactly. This proves minimaxity. If $k=1$, the result reduces to the interval midpoint; if $l=u$, it reduces to the fixed-mass result.

For $k=2$, $l=1/4$, $u=1$, the forecast places $1/6$ on the old domain and $5/12$ on each new point; its worst-case loss is $7/12$. The archived December 13 Lean package contains `IntervalExpansion.interval_minimax` and an independent 126-case linear-programming receipt. Those are recovered validation records, not a new replay in this revision. The result assumes unchanged old relative odds and arbitrary allocation on the new block. If the statistic fiber is smaller, only the upper bound transfers without a new lower-bound argument. The geometry may be subsumed by earlier results on total-variation centers of credal sets; priority remains open.


# 6. The evolution of possibility

## 6.1. Epistemic refinement versus temporal expansion

Let $\Omega$ be a fixed set of complete candidate histories of an environment and let $H_t\subseteq\Omega$ be those consistent with the evidence available at stage $t$. If evidence is sound, accumulating, and interpreted under a fixed model, then

$$H_{t+1}=H_t\cap E_{t+1}\subseteq H_t. \tag{10}$$

No expansion of this full hypothesis set occurs. Apparent expansions can arise from revising a premise, enlarging the carrier, changing the model, or moving the time coordinate at which histories are projected.

Let $\pi_t:\Omega\to X$ return the state of a history at time $t$, and define $S_t=\pi_t(H_t)$. Despite (10), $S_{t+1}\subseteq S_t$ need not hold. Even a single completely specified history can move from state $a$ to state $b$. More importantly, one presently possible configuration can admit multiple subsequent configurations, making the projected domain larger.

**Proposition 6.1 (fixed-coordinate monotonicity).** For a fixed map $\pi:\Omega\to X$, accumulation of sound evidence implies $\pi(H_{t+1})\subseteq\pi(H_t)$. The assertion does not extend to a time-varying map $\pi_t$.

*Proof.* The image of a subset under a fixed map is a subset of the image. For the failure with moving maps, consider two histories that agree on $a$ at time 0 and differ between $b$ and $c$ at time 1; retain both histories throughout. Then $S_0=\{a\}$ and $S_1=\{b,c\}$. $\square$

This distinction prevents an equivocation between discovering a new possibility and causing a new possible state. Under a fixed complete-history model, the first can be a change in knowledge, while the second can be a change in the state-time projection of that model. An intervention that changes the transition mechanism must be represented explicitly rather than treated as mere evidence.

## 6.2. Admissibility as a directed boundary

Let $R_t\subseteq X\times X$ be a transition relation. For $A\subseteq X$, write

$$R_t[A]=\{y:\exists x\in A,\ (x,y)\in R_t\}.$$

If $S_t$ is the current possible-state domain and $A_t\subseteq S_t$ is the domain retained by an enforceable selection operation, the next reachable domain is

$$S_{t+1}=R_t[A_t]. \tag{11}$$

The inclusion $A_t\subseteq S_t$ imposes no inclusion of $S_{t+1}$ in $S_t$. An admitted continuation can open possibilities not previously present. This is the sense in which admissibility becomes a boundary: it selects which current configurations contribute transitions to the subsequent domain.

Equation (11) concerns existential reachability under the stated relation, not robust safety. In an action-controlled system, the selection must be realizable with available actions and information. If the environment chooses among nondeterministic successors, robust viability requires universal quantification over those successors, not merely existence [4, 5]. A proposed selector that removes outcomes the agent cannot control does not enforce a physical boundary; it defines a conditional or hypothetical model instead.

**Definition 6.2 (possibility update).** For a given nonnegative weight $w_t$, a rule $v_t$ and relation $R_t$, define the domain update on nonempty positive-weight sets by

$$\begin{aligned}
\mu_t&=\mu_{S_t},\\
A_t&=\{x\in S_t:v_t(x,\mu_t)=1\},\\
S_{t+1}&=R_t[A_t].
\end{aligned} \tag{12}$$

The notation $\mu_{S_t}$ uses the current $w_t$. If weights, rules or transition relations depend on history, that history or an adequate sufficient state must be included in the update. A zero normalizer or empty successor is an explicit failure state, not an invitation to fabricate a probability distribution. A rule based on model likelihood is not automatically a sound impossibility certificate.

This gives the proposed causal recursion:

$$\boxed{S_t\ \longrightarrow\ \mu_t\ \longrightarrow\ A_t\ \longrightarrow\ S_{t+1}.} \tag{13}$$

The operators play distinct roles. The first map needs a weighting principle, the second needs a declared criterion, and the third needs a transition mechanism. None is derived from the name of its input alone. The possibility expansion is an evolving domain, not the claim that possibility uniquely generates probability.

## 6.3. Exact recurrence and expansion examples

**Example 6.3 (endogenous two-cycle).** Let $X=\{a,b,c\}$, fixed weights $w=(3,1,2)$, and admit a candidate if its normalized probability is at least $2/3$. Let $R(a)=\{b,c\}$ and $R(c)=\{a,b\}$, with any fixed choice of $R(b)$. Starting from $S_0=\{a,b\}$, the law assigns $(3/4,1/4)$ to its elements, so only $a$ is admitted. Thus $S_1=\{b,c\}$. The law on $S_1$ is $(1/3,2/3)$, so only $c$ is admitted and $S_2=\{a,b\}$. The process repeats.

The weight and rule never change, yet the domain, normalization and admitted state alternate. This is a set-valued reachability example in which the selected candidate is unique; it is not a claim that a physical law spontaneously rejects low-probability events.

**Example 6.4 (strict expansion after contraction).** Let $S_0=\{a,b\}$, retain $A_0=\{a\}$, and let $R(a)=\{c,d,e\}$. Then $|A_0|<|S_0|<|S_1|$, where $S_1=\{c,d,e\}$. A restrictive present selection can enlarge the subsequent domain. The result depends on the chosen transition relation, not on normalization alone.

**Proposition 6.5 (finite recurrence bound).** Suppose $|X|=n$, the reference weights, rule and relation are fixed, and the deterministic set update (12) is defined for every encountered nonempty domain until failure. The trajectory either fails, reaches a fixed point, or enters a periodic orbit. A repetition must occur within $2^n$ successive nonempty domains if failure does not occur first.

*Proof.* There are at most $2^n-1$ nonempty subsets. A sequence of $2^n$ such subsets contains a repeated domain. Determinism forces identical subsequent evolutions from identical domains. $\square$

The bound does not establish a short orbit or convergence. If weights or other unbounded state variables evolve independently, the argument does not apply to the domain alone.

# 7. Reflexive admissibility and the obstruction to self-consistency

The preceding recurrence uses a probability-dependent rule. We now examine a more restrictive situation: a law must be consistent with applying its own admissibility rule. This arises when the forecast participates in the selection of the distribution that is subsequently forecast. It is related to performative prediction [6] but is posed here as a conditioning problem.

Let $A(p)$ be a rule selecting a subset of $X$ based on the probability law $p$. Define a partially defined map

$$\mathcal F(p)=p(\cdot\mid A(p))\quad\text{if }p(A(p))>0.$$

**Theorem 7.1 (self-consistent conditioning).** A law $p$ is a fixed point of $\mathcal F$ if and only if $p(A(p))=1$.

*Proof.* If $p(A(p))=1$, conditioning has no effect. Conversely, if the conditional law equals $p$, the conditional law gives $A(p)$ probability one, so $p$ does as well. $\square$

This simple criterion is powerful because it can prove nonexistence without iterating the rule.

**Corollary 7.2 (threshold obstruction).** Let $|X|=n$ and fix $c>0$. Set $A(p)=\{x:0<p(x)<c\}$. A self-consistent law exists if and only if $nc>1$. In particular, for a binary domain and $c=1/2$, there is no self-consistent law.

*Proof.* At a fixed point all positive-probability atoms must have probability strictly below $c$. With at most $n$ atoms their sum is strictly below $nc$, so $nc>1$ is necessary. If $nc>1$, the uniform distribution satisfies the criterion and is fixed. $\square$

For the binary case, $p=(0.4,0.6)$ initially admits only the first outcome. Conditioning produces $(1,0)$, at which neither outcome qualifies. The first admission was correct for the pre-operation law and incorrect for the post-operation law. The criterion has not changed, but its input has. There is no contradiction in classical logic, only a failure of self-consistency.

## 7.1. Information is not the same as intervention

Learning that an event satisfies a known rule does not necessarily supply information that changes a probability law. Even when an observation changes a belief by Bayesian conditioning, the underlying physical state need not be disturbed. A query that physically or computationally transforms the state is different.

For a finite state space, model a query $q$ as a stochastic instrument $K_q(s,y,s')$, the probability of observing result $y$ and entering state $s'$ from $s$. The sum over $y,s'$ is one for each $s$. Let $v(q;s)$ be a Boolean claim about admissibility at $s$.

A sound positive certification is a result $y=+$ that can occur only when $v(q;s)=1$. It is *stable* if all transitions with $K_q(s,+,s')>0$ also satisfy $v(q;s')=1$. Soundness before a query does not imply stability after it.

**Proposition 7.3.** A sound positive query remains valid after every positive outcome if and only if its positive-result transition relation maps the relevant admitted pre-states into the admitted post-state domain.

*Proof.* Expand the universal condition over the support of $K_q(s,+,s')$. $\square$

Classical examples suffice: a destructive feasibility test can verify that a resource existed while consuming the resource needed for the next action. Quantum measurement supplies an important mathematical analogy, but quantum dynamics are not necessary for the result. Ideal repeated projective measurements do not generally exhibit this specific self-invalidation: their successful projection is idempotent. Disturbance, changed conditions, or intervening dynamics are required.

The reflexive model motivates a new decision objective: not merely the value of obtaining information, but the value of obtaining it *under the state changes caused by obtaining it*. A model must account for the query cost and the resulting successor state. Whether such an instrument can be represented efficiently by an evolving residual state is an open question.

# 8. The present between two boundaries

A time-directed process may be evaluated relative to a prescribed future constraint without knowledge of the actual realized future. This is a classical construction and provides an important exact baseline for the possibility expansion.

Let $X$ be finite, let $G_t$ be row-stochastic transition matrices for $0\le t<T$, and let $\alpha_0$ be an initial probability vector. A terminal event is specified in advance by its indicator vector $g$. Define forward and backward messages by

$$\alpha_{t+1}=G_t^\top\alpha_t,\qquad \beta_t=G_t\beta_{t+1},\qquad \beta_T=g. \tag{14}$$

The quantity $Z=\alpha_t^\top\beta_t$ is constant in $t$ because

$$\alpha_{t+1}^\top\beta_{t+1}=\alpha_t^\top G_t\beta_{t+1}=\alpha_t^\top\beta_t.$$

For $Z>0$, the conditional marginal given the terminal event is

$$\rho_t(x)=\frac{\alpha_t(x)\beta_t(x)}{Z}. \tag{15}$$

The conditional transition from states with $\beta_t(i)>0$ is

$$G_t^g(i,j)=\frac{G_t(i,j)\beta_{t+1}(j)}{\beta_t(i)}.$$

Its rows sum to one by (14). These are ordinary forward–backward and Doob-conditioning identities, related to the classical Schrödinger problem [8]. They are not new probability laws proposed by this paper.

## 8.1. Boolean resolution of a two-boundary domain

Write $E_t(i,j)=1$ if $G_t(i,j)>0$. Let $F_0(i)=1$ if $\alpha_0(i)>0$, and $B_T=g$. The Boolean messages are

$$\begin{aligned}
F_{t+1}(j)&=\bigvee_i(F_t(i)\land E_t(i,j)),\\
B_t(i)&=\bigvee_j(E_t(i,j)\land B_{t+1}(j)).
\end{aligned}$$

**Theorem 8.1 (two-boundary possibility).** A state at time $t$ belongs to a path of positive probability connecting the initial support to the terminal event if and only if $F_t(i)\land B_t(i)=1$. Equivalently, $\alpha_t(i)\beta_t(i)>0$. If $Z>0$, the set of such states is precisely the support of $\rho_t$.

*Proof.* The forward Boolean recursion expresses existence of a supported prefix by induction; the backward recursion expresses existence of a supported suffix by reverse induction. When both exist, concatenate them at $i$. The product of their supported weights is positive, since the path is finite and every supported transition is positive. Conversely, any supported complete path supplies both witnesses. Nonnegative finite sums in (14) are positive precisely when at least one summand is positive, giving the equivalence with the messages. Equation (15) gives the last assertion. $\square$

The theorem is standard reachability expressed in the same language as the probability calculation. Its relevance is that a property constant on the joint Boolean domain is resolved without computing the weights, by Theorem 3.1. If the goal is known only through a history-dependent predicate, the transition state must first be augmented to represent that predicate correctly. If $Z=0$, the boundaries are incompatible and no conditional law is defined.

## 8.2. An adjoint representation

For a finite-dimensional continuous-time generator $L$ in column-vector convention, consider

$$\dot\alpha=L\alpha,\qquad \dot\beta=-L^\top\beta.$$

The second equation is solved backward from its terminal condition. They conserve the pairing $\beta^\top\alpha$. This follows directly by differentiation. The paired equations are first order and arise from the bilinear action

$$\mathcal S[\alpha,\beta]=\int_0^T\beta^\top(\dot\alpha-L\alpha)\,dt$$

under compactly supported variations in the interior. Endpoint conditions must be supplied independently or through suitable boundary terms. This is an adjoint variational construction, not the relativistic Dirac equation, and the existence of a conserved pairing does not establish conservation of an independent physical potential.

The mathematical asymmetry is now explicit: information about reachable prefixes and information about feasible suffixes enter from different boundaries. The joint domain represents both constraints, not a signal from the actual unknown future. Conditioning on a known goal, smoothing with observations already received, and physical retrocausality are different phenomena. This paper makes no assertion of the third.

# 9. Survival Mechanics beyond a fixed reporting state

The companion relation to [1] is now precise. The original joint state $J(h)=(\varepsilon(h),\kappa(h))$ is defined for a predictive process and a declared residual rule. For an evolving problem, the rule, weighting and control regime may themselves change. Their dependence on history must be represented before the old sufficiency result can be invoked.

## 9.1. Objective-relative residual equivalence

Let $\Sigma^*$ be finite words over a finite alphabet and $o(h)$ an output defined for every history. The output could be a certified property, a vector of selected expectation reports, or an admissibility boundary with an explicit failure status. Define

$$h\sim_o h'\quad\Longleftrightarrow\quad o(hz)=o(h'z)\text{ for all }z\in\Sigma^*.$$

**Proposition 9.1 (minimal update-closed reporting state).** The relation $\sim_o$ is a right congruence. Its quotient admits a deterministic update by each symbol, produces $o(h)$, and is coarsest among deterministic states that reproduce $o$ for every history and every future extension.

*Proof.* If $h\sim_o h'$, then for any symbol $a$ and word $z$, equality of $o(haz)$ and $o(h'az)$ follows by taking the continuation $az$. This proves right congruence and makes the quotient update well-defined. The empty continuation gives equality of current outputs. Any deterministic reporting state equal on $h,h'$ must, by deterministic updating, remain equal after every common continuation; it must therefore refine $\sim_o$. $\square$

This is the classical Nerode/Moore reporting construction, already developed in [1], applied here to an objective-relative output family. It is not a new canonical-machine theorem. Its importance is that it specifies the correct target of state reduction: not an arbitrary internal representation but the exact report and its future update requirements. A low-rank report at one time (Theorem 3.4) does not guarantee a low-dimensional state closed under all future updates.

If some future histories are undefined because an intervention or observation is infeasible, add an explicit undefined/failure output and specify how it propagates. The controlled analogue must encode the allowed experiments and distinguish counterfactual interventions from observations [3].

## 9.2. The restricted hypothesis of selective prediction

Consider an agent that has a sound possibility set $S$ and a family of objectives. Before computing a full forecast it could ask whether the objective is constant on $S$, or whether every compatible law selects the same optimal action. If so, prediction of the unresolved distinction is unnecessary for that objective. If not, it can seek the particular information needed by the report or decision. The candidate procedure is:

1. Specify the objective and its governing conditions.
2. Obtain sound certificates of feasible, excluded and unresolved candidates, or a sound overapproximation of the feasible domain.
3. Resolve the objective deductively wherever possible. If a property is constant on the overapproximation, its value is also constant on the true nonempty domain.
4. When necessary, estimate the objective-relevant expectations or comparisons; do not manufacture certainty from low estimated probability.
5. Account for query disturbance, enforceable selection, and the successor relation before updating the possible domain.

The hypothesis is that such selective inference can improve resource-adjusted reasoning when many objectives are constant on large feasible domains or depend on few probability coordinates. It is not a universal theorem of intelligence. Certification can be harder than prediction, sound constraints may be unavailable, and a generic predictor may already learn an equivalent sufficient statistic. Evaluation must include the cost of proving that a forecast can be omitted.


## 9.3. Mandatory feasible domains and certificate-budget reduction

The distinction between epistemic refinement and changed reachability has an additional quantitative consequence when configurations are finite sets of commitments and the feasibility rule is down-closed. For a fixed rank $r$, let $D$ be the currently certified feasible ideal with a rank-$r$ witness. In the revised *Likely and Allowed*, Sections 7.6–7.8, the maximal number of minimal exclusions in any rank-$r$ completion is exactly the width of the poset of sets of size at most $r+1$ outside $D$. This is not simply a central-layer count: for arbitrary mandatory feasible configurations a restricted-shadow correction is necessary. The companion receipt enumerates 7,774 ideals; on five commitments, 997 of 7,580 violate the central-layer estimate, and 205 even violate the largest-layer estimate.

The completion width is decreasing and supermodular on mandatory ideals sharing a fixed rank witness. The proof uses a redistribution of two maximizing antichains into an antichain in the union of their upward-closed complements and another in their intersection, preserving total cardinality. Therefore for a set $S$ of soundly certifiable additions, the reduction in worst-case certificate count $g(S)=W_r(D)-W_r(D_S)$ is monotone submodular. A greedy cardinality-budget policy inherits the classical $1-1/e$ approximation bound for this particular objective. This is a deterministic, structural alternative to probability-based evidence prioritization: probability may propose candidates, but an admission still requires a sound certificate. The optimization does not resolve an unknown feasibility oracle, change the underlying rule, measure proof length, or demonstrate practical efficiency. Changing the rank cap or introducing false admissions invalidates the argument. The full theorem, proof, dual certificates and independent finite tests are given in the revised main paper. The new Lean formalization is pending; archived earlier Lean validation does not cover it.


# 10. Geometric extensions: hypotheses, not premises

The recursive structure motivates a separate question about the geometry of informational transport. In ongoing RAD and Survival Mechanics research, I consider complementary operations on a shared evolving state and investigate what information is lost when their dynamics are projected into a smaller representation. Neither the algebra nor the topology is necessary for Theorems 3.1–8.1.

For a matrix $T$ with orthonormal rows, let $\Pi=T^\top T$ be the retained-space projector. For two linear operators $A,B$ define the projected commutator defect

$$\Delta_Q(A,B)=TA(I-\Pi)BT^\top-TB(I-\Pi)AT^\top.$$

Inserting $I=\Pi+(I-\Pi)$ gives the exact identity

$$T[A,B]T^\top=[TAT^\top,TBT^\top]+\Delta_Q(A,B).$$

This measures the antisymmetric two-step interaction mediated through omitted dimensions. It need not capture symmetric products or all long-history effects. It vanishes for the full projection $\Pi=I$ even when the full operators fail to commute. It is not, without additional construction, a topological invariant or a complete memory kernel.

A candidate geometry is the Klein bottle, obtained by gluing two Möbius bands along their boundaries. Its fundamental group has a presentation $\langle a,b\mid a^2=b^2\rangle$ and is non-Abelian but virtually Abelian [9]. Selected internal holonomies can satisfy this relation while failing to commute. For example, left quaternion multiplication by $i$ and $j$ gives $U^2=V^2=-I$ and $UV=-VU$. The resulting representation has image $Q_8$; it is not a faithful representation of the infinite fundamental group. The Lie bracket and finite group commutator are different operations. These facts do not establish a general cognitive architecture or a physical reversal of time.

The proposed research is to investigate whether a twisted internal transport model can maintain objective-relevant information through changing possibility boundaries, and whether the $Q$-defect helps restore information lost by compression. A legitimate test must distinguish the base topology, the chosen internal operators, the representation capacity and the readout. A phase-blind readout cannot detect a global sign. A topology-compatible model may also be too restrictive to represent the non-solvable group states needed in a general state-tracking benchmark. The broader learned transition algebra may need to be independent of the selected topological holonomies.

I leave these questions to a separate geometric investigation. No empirical result from such an architecture is used as evidence for the theorems here.

# 11. Prior work, testable claims and limitations

Computational mechanics defines predictive states by equality of conditional future laws [2]. The earlier paper [1] adds a residual-language reporting requirement. Controlled predictive state representations use future action–observation tests [3]. Strong planning and viability theory already address successful or safe continuation without a complete probability law [4, 5]. Performative prediction treats distributions influenced by deployed predictions [6]. Imprecise probability treats sets of compatible laws [7], and Schrödinger bridge theory supplies established two-boundary probabilistic constructions [8]. These are substantive antecedents, not merely analogies.

The paper's proposed contribution is to organize objective-relative prediction, common-reference changes in support, and reflexive admissibility as extensions of the original Survival Mechanics reporting problem. The exact formulas have direct proofs, but their priority and broader usefulness require independent assessment. In particular, the minimax expansion theorem should be compared with constrained simplex estimation and contamination models; the support displacement formula with conditional probability metrics and overlap coefficients; and the rank theorem with classical linear sufficient statistics and realization theory.

## 11.1. Experimental and mathematical falsification

| Proposed claim | Decisive check |
|:--|:--|
| Support change explains probability displacement | Check common-reference odds on every persisting pair; varying weights can invalidate the model. |
| Prediction can be omitted for a task | Compare exact objective answers and total certification-plus-inference cost against an ordinary predictor. |
| A limited report reduces necessary state | Test update closure on every allowed extension; exhibit equal retained reports with divergent future outputs if closure fails. |
| Reflexive admissibility stabilizes | Enumerate or solve fixed points for the specified selector; report empty domains, cycles and multiple solutions. |
| Backward feasibility improves reasoning | Compare with standard Boolean reachability and forward–backward algorithms; provide identical terminal constraints to all methods. |
| Twisted geometry or Q improves state tracking | Use matched state dimension, parameter and compute budgets, untwisted and Q-free controls, and independent test lengths. |

The finite algebra and probability results can be checked by enumeration, exact rational arithmetic and symbolic manipulation. Such checks are independent of neural-model performance. A causal state-tracking benchmark must not receive the unseen suffix or true terminal label. A conditioned benchmark is a different task and must be labeled as such.

## 11.2. Limitations

The formal probability results assume finite carriers. The support displacement identity assumes a fixed common reference weight, and the expansion minimax result assumes known total new mass and retained conditional law. The rank theorem concerns exact linear statistics, not arbitrary encodings or the difficulty of computing them. The recurrence assumes the declared selector is operationally enforceable when interpreted as physical reachability. No sound certification procedure for arbitrary learned tasks is supplied. No claim is made that a scalar asymmetry index determines the whole law, that absolute potential is identifiable, that a fixed point always exists, or that the proposed computational geometry is necessary. The paper does not derive a universal optimal RAD corridor, solve general planning complexity, or establish physical acausality.

# 12. Conclusion

*Likely and Allowed* asks what must be retained to describe what a process is likely to do and what a rule permits it to do. The possibility expansion asks what must be resolved before either description becomes necessary, and what happens to that domain as the system continues.

Possibility and admissibility, when evaluated under identical conditions, are not independent predicates. The separation worth preserving is between a feasible domain and a measure on it, between an assertion about a fixed history and a transition to a new state, and between an unresolved future and an unresolved objective. Theorems 3.1 and 3.4 make the latter distinction exact. The common-reference displacement formula makes expansion and contraction measurable, while the turnover coordinate identifies what a signed net change misses. The expansion minimax bound identifies uncertainty that survives even complete knowledge of the old law. Reflexive conditioning can invalidate its own criterion, and future boundary conditions can constrain present states without invoking physical retrocausality.

The resulting picture is not that probability should be eliminated. It is that probability should not be assumed necessary for every act of reasoning. A future may remain unknown in every detail that does not matter to the task. Where probability is necessary, it should resolve the consequential uncertainty. Where the governing conditions already settle an objective, deduction has done the work. Where the system acts on its own predictions or constraints, the subsequent domain must be calculated under the changed conditions.

The proposed research direction is an intelligence that tracks not only what can happen and what is likely to happen, but what must be known in order to proceed. The possibility expansion is a finite mathematical framework for examining that claim, not its final proof.

# References

1. Carter, J. M. (2026). *Likely and Allowed: The Joint State of Prediction and Admissibility*. Zenodo, version 1.0. [doi:10.5281/zenodo.24093939](https://doi.org/10.5281/zenodo.24093939). Repository: [Survival Mechanics](https://github.com/ivybe1337/Possibility-Mechanics).
2. Shalizi, C. R., & Crutchfield, J. P. (2001). Computational mechanics: Pattern and prediction, structure and simplicity. *Journal of Statistical Physics*, 104. [Preprint](https://arxiv.org/abs/cond-mat/9907176).
3. Littman, M. L., Sutton, R. S., & Singh, S. (2001). Predictive representations of state. *Advances in Neural Information Processing Systems 14*. [Proceedings](https://proceedings.neurips.cc/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html).
4. Cimatti, A., Roveri, M., & Traverso, P. (1998). Strong planning in non-deterministic domains via model checking. *AIPS 1998*. [Proceedings record](https://research.aimagazine.org/Library/AIPS/1998/aips98-005.php).
5. Aubin, J.-P., Bayen, A. M., & Saint-Pierre, P. (2011). *Viability Theory: New Directions*. Springer. [Book DOI](https://doi.org/10.1007/978-3-642-16684-6).
6. Perdomo, J., Zrnic, T., Mendler-Dünner, C., & Hardt, M. (2020). Performative prediction. *Proceedings of Machine Learning Research*, 119, 7599–7609. [Proceedings](https://proceedings.mlr.press/v119/perdomo20a.html).
7. Walley, P. (1991). *Statistical Reasoning with Imprecise Probabilities*. Chapman & Hall.
8. Léonard, C. (2014). A survey of the Schrödinger problem and some of its connections with optimal transport. *Discrete and Continuous Dynamical Systems*, 34(4), 1533–1574. [Preprint](https://arxiv.org/abs/1308.0215).
9. Hatcher, A. (2002). *Algebraic Topology*. Cambridge University Press. [Author's online edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf).

# Appendix A. Verification

**Revision coverage.** The December 13 recovered Lean baseline has a repaired companion proof module, interval-mass minimax proof and additional interfaces; see `lean/COVERAGE.md` for the partial statement map and archived checks. New Section 9.3 refers to mathematically proved and independently finite-tested results in the revised main paper; these are not freshly Lean-verified. The current revision does not claim a complete machine-checked manuscript.


Every result here has a text proof. The script `verify_possibility_expansion.py` checks in exact rational arithmetic the displacement identity and the signed-turnover formula on every pair of domains over a four-point carrier with weights in $\{0,1,2,3\}$, odds preservation and the support condition of Proposition 4.3, the table of Section 4.3, the identities of Section 4.2 with and without a regularizer, the minimax value of Theorem 5.1 against vertex and interior allocations, Examples 3.2, 3.6, 5.3, 6.3 and 6.4, the threshold obstruction of Corollary 7.2, the two-boundary messages of Theorem 8.1 against path enumeration on 300 random supports, and the projected-commutator identity and quaternion holonomies of Section 10. The original v0.1 draft had no checked Lean companion. The recovered December 13 baseline includes a subsequently compiled companion module and partial extensions, as mapped in `lean/COVERAGE.md`. The new mandatory-feasibility extension has not yet been freshly kernel-checked.
