# How close can a counterexample be to a complete family?

AI-assisted research note, 15 December 2026. Independent review pending.

In the [four-team case of Erdős problem 1020](https://www.erdosproblems.com/1020), two familiar constructions are all teams meeting three players and all teams drawn from a fixed group of 4r−1 players. The [earlier local bound](../README.md) concerns the first. Here we address the second.

Let F be a family of r-element teams on n players with no four pairwise disjoint members. Suppose

    r ≥ 8,    n ≥ 4r+1,    |F| > D(n) = C(n,r) − C(n−3,r),

where C is the binomial coefficient. For **every** group of 4r−1 players, more than **10.8%** of the possible teams within the group must be missing. The following integer bounds are stronger.

| Team size | Group size | Minimum missing inside each group | Minimum teams touching the two remaining players at n=4r+1 |
|---|---|---|---|
| 8 | 31 | 909,633 | 1,052,140 |
| 9 | 35 | 8,072,870 | 9,417,775 |

The last column counts a team touching both players once. The claim concerns a hypothetical strict improvement. It does not prove that such a family exists or rule it out altogether.

## 1. A bound on each outside choice

Fix a group U of m=4r−1 players. Put K=C(m,r), let h be the number of missing teams in U, and put q=h/K. Fix a nonempty set of i outsiders. Let k=r−i. Among k-subsets of U, let p be the fraction that form a team of F when joined to exactly these outsiders.

For any successful k-set B there are at least 3r players in U outside B. Sample three disjoint r-sets uniformly there. One must be missing, since B with its outsiders completes a fourth disjoint team. Each marginal is uniform. Thus a random r-set avoiding B has missing probability at least 1/3.

Sample B and A uniformly among disjoint k- and r-sets of U. Let g(B) indicate success and f(A) indicate absence. Then

    p(1/3−q) ≤ Cov(g(B),f(A)) ≤ sqrt[λ p(1−p) q(1−q)],
    λ = rk / ((m−r)(m−k)).

For completeness, let T take a function of A to its conditional mean given B. With uniform inner products its adjoint averages in reverse. On the r-layer let V_j be spanned by indicators of containing a specified subset of size at most j. For a j-set S, the average of its containment indicator is

    (r)_j / (m−k)_j times the indicator that B avoids S,

where parentheses denote falling factorials. Expand avoidance by inclusion-exclusion. Modulo degree j−1, the result is the containment indicator on the k-layer times (−1)^j and that ratio. Apply the adjoint in the same way. On V_j modulo V_(j−1), the operator T* T therefore acts by

    (r)_j (k)_j / ((m−k)_j (m−r)_j).

Above degree k this scalar is zero. Self-adjointness makes the scalar action exact on the orthogonal difference of consecutive spaces, and V_r is the full function space. The factors decrease the product since m≥r+k. The largest eigenvalue off constants is at most the j=1 value λ. Cauchy–Schwarz applied to the centred indicators proves the covariance bound. For k=0 the conditional mean is constant and the covariance is zero.

When q<1/3, squaring gives

    p ≤ f_i(q) = a_i q(1−q) / [(1−3q)^2 + a_i q(1−q)],
    a_i = 9r(r−i) / [(3r−1)(3r−1+i)].

The case p=0 is immediate. In particular 0≤a_i≤1. For 0≤q≤t≤1/8 with t>0, one has f_i(q)≤(q/t) f_i(t). After cancelling the common factors, the difference of cross products is

    (t−q) [5−9(q+t−qt)−a_i(1−q)(1−t)] ≥ 0.

## 2. The case of two outsiders

First suppose n=m+2. Write δ=(D(n)−K)/K=(r−2)(r−1)/[3(3r+1)(4r−1)]. The two possible single outsiders and the one pair give the necessary inequality

    δ+q < (2/3) f_1(q) + [(r−1)/(3(3r+1))] f_2(q).

Set t=27/250. At t, the left side minus the right side equals

    [17461074276 r^4 + 1725763630056 r^3 + 690125200292 r^2
       − 1631608961205 r + 407950415158]
    / [750 (4r−1)(51873r−23312)(311238 r^2−108378r−28561)].

This is positive for r≥8, since the cubic term alone outweighs the negative term. The chord bound in section 1 and δ>0 now exclude every q≤t. The Python script checks the identity by exact interpolation. The denominators of the simplified f terms at t are respectively 2(51873r−23312) and 311238 r²−108378r−28561. Clearing those and the two linear factors gives degree at most five, so six distinct evaluations suffice.

For the sharper integers let E=D(n)+1−K. Put U_i(h)=C(m,r−i) f_i(h/K). A strict improvement requires at least E+h teams touching outsiders. The following endpoint tests rule out h≤H by the same chord argument.

| r | K | E | H | Test |
|---|---|---|---|---|
| 8 | 7,888,725 | 142,507 | 909,630 | 2U₁(H)+U₂(H)<E+H |
| 9 | 70,607,460 | 1,344,905 | 8,072,869 | 2U₁(H)+U₂(H)<E+H |

At rank eight, h=909,631 and 909,632 also fail after rounding each outside choice down separately. The next integer in each rank passes only this necessary test.

## 3. More players

Keep U fixed and select any two outsiders to form a base of size 4r+1 together with U. Suppose the claimed missing-team bound fails, so q≤1/8. The base contains at most D(4r+1) members by section 2, since the same h would violate its conclusion if there were more.

Partition other teams according to their exact nonempty set of extra players beyond the base. If j extras are fixed, write l=r−j. Further condition on which of the two base outsiders occur, leaving k≤l members in U. The bound of section 1 applies to each such choice. When k>0,

    f_i(q) ≤ a_i q(1−q)/(1−3q)^2 ≤ (7/25) [3r/(3r−1)] k/r < 3k/(10r).

Here q(1−q)≤7/64 and (1−3q)^2≥25/64. The k=0 density is zero. Averaging gives density at most 3l/(10r) among all l-subsets of the base. For l≥1 the fraction meeting a fixed triple is larger, since even meeting two specified players gives

    [l/(4r+1)] [2−(l−1)/(4r)] > 3l/(10r).

At l=0 both counts vanish. Summing over exact extra sets, F cannot beat the family meeting a fixed triple in the base. This contradiction proves the extension.

## Reproduction and limits

Run the following from this directory.

- `python3 core.py` checks the exact endpoint arithmetic, rounding, polynomial identity and sample inequalities.
- `lean Core.lean` with Lean 4.19.0 checks the endpoint and rounding comparisons and an integer transfer lemma conditional on a scaled upper bound.
- `isabelle build -D .` with Isabelle2026 checks the covariance-to-density algebra and the chord inequality.

The spectral decomposition, combinatorial sampling, and application to arbitrary families are written arguments. Neither proof assistant verifies the full theorem. No priority claim is made. The remaining challenge is to control families far from both constructions. This note treats four forbidden disjoint teams.

Text under CC BY 4.0 and code under Apache-2.0.
