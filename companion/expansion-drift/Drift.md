# When expansion changes the old odds

Research supplement to The Possibility Expansion v0.2 §5.1 • 14 December 2026

## D1. An exact radius with two possible old distributions

Take disjoint finite blocks S and B with k = |B| ≥ 2. Two regimes have old subprobability vectors a and b, respectively of masses 1−l and 1−u, with 0 ≤ l ≤ u ≤ 1. The new block receives the remaining mass in any allocation. Forecasts may be any law on the union. Loss is half the sum of absolute coordinate errors.

Write cᵢ = min(aᵢ,bᵢ) and d = 1−Σcᵢ. Then u ≤ d ≤ 1. **All dependence of the minimax value on the old vectors factors through d.** Constructing the forecast still needs the vectors. The least achievable worst loss is

$$R=\max\left\{\frac d2,\frac{d+(k-2)u}{k},\frac{d-l+(k-1)u}{k+1}\right\}.$$

Lean statement Drift.minimax proves existence at every budget exactly when that budget is at least R. Drift.endpoint gives an exact test for every optimal forecast by setting the budget to R. For each regime (a,l) and (b,u), the old overlap plus the smaller of its new mass and the forecast's least new coordinate must be at least 1−R. This describes all optimizers without assuming symmetry.

**Necessity.** Let m be the smallest new forecast coordinate. A point allocation there minimizes new overlap, since for any law v, min(qⱼ,e vⱼ) ≥ vⱼ min(m,e). The two old overlaps together are at most 1−km+Σcᵢ by the coordinatewise minimum inequality. A budget r thus requires

$$2r\ge d+km-\min(m,l)-\min(m,u),\qquad m\ge u-r.$$

Bounding the minima by m,m gives both the first and second terms using m ≥ 0 and m ≥ u−r. Bounding them by l,m gives the third.

**Attainment.** Set m=max(0,u−R), x=d−R−min(m,l), y=d−R−m. The three bounds give x+y+km ≤ d by splitting at m=0 and m=l. Also 0 ≤ x ≤ d−l and 0 ≤ y ≤ d−u. Start with c, add x in proportion to a−c and y in proportion to b−c. Use zero for a zero residual. Spread d−x−y uniformly over B. Both overlap tests pass. This argument includes ties and zero masses.

## Consequences and limits

* Under fixed old odds d=u. The formula reduces to the earlier interval result. More generally coordinatewise b ≤ a suffices. For two new points, l=u=1/4, a=(3/4,0), b=(0,3/4), the fixed-odds answer 1/8 fails. The actual radius is 1/2. Keeping only the new mass loses information.
* Optimal forecasts need not be unique. For a=(1/2,1/2), b=(0,0), l=0, u=1, k=2, every split of 1/3 on the old block with 1/3 on each new point passes. These examples are hand deductions.
* Convex mixing of the two regimes preserves the answer by convexity of absolute loss and inclusion of both endpoints. This corollary is on paper. Arbitrary intermediate drift is excluded. Even identical endpoints with l=u=0 have zero radius while adding a disjoint third old law gives radius 1/2. For k=1 there are just two targets, giving (d−l)/2 by midpoint and triangle inequality. The Lean result explicitly requires k ≥ 2.
* The decisive next test for multiple regimes is whether pairwise radii suffice. They fail already for three disjoint old point masses and no new mass. Each pair costs 1/2, the triple costs 2/3 by the least-coordinate argument. Higher intersections matter.
* No claim of priority. The overlap identity is classical (see [Scheffé identity](https://nowak.ece.wisc.edu/SLT14/lecture21.pdf)). The proposed contribution is the specialized three-term solution under drift. General polyhedral center theory may subsume it. No inference about learning or cognition follows.

## Verification

Run with the pinned toolchain and manifest from this directory. Use lake exe cache get, lake build, lake env lean FullAudit.lean, lake env bash replay.sh, then python validate.py with NumPy and SciPy. The replay script excludes the legacy print driver Audit.lean. The new module was replayed separately in drift.log. The first interrupted replay crashed during toolchain installation. The rerun is in replay.log. This uses the same Lean kernel. The audit checks project theorem dependencies against propext, Classical.choice and Quot.sound. Counts include generated declarations. Linter warnings remain. The LP independently enumerates events and endpoint vertices and optimizes over unrestricted laws, then tests the explicit construction. Numerical tests are not proofs.

The package uses the recovered working tree, including ExactRank, Defect and Regret. Only Drift.lean and its root import are new proof work here. Existing modules were rechecked, without claiming formal coverage of every manuscript statement. The most important unresolved bridge is whether an actual reporting state realizes both complete families. If it only bounds them externally, only the upper guarantee transfers.
