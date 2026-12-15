# A stronger exclusion at every triple via two averaging operators

AI-assisted working argument. Independent review pending. The integer endpoint checks are exact. The combinatorial and operator arguments below are written proofs.

Let r≥8, n≥4r+1. Suppose a family of r-sets has no four mutually disjoint members and exceeds C(n,r)−C(n−3,r) in size. For every triple C the number e of members missing the triple must satisfy

    e > C(4r−2,r)/8.

We obtain stronger integer thresholds for the two ranks of interest.

| Rank | First n | Required minimum e for all n from there |
|---|---|---|
| 8 | 33 | 841,356 |
| 9 | 37 | 7,420,240 |

The key observation is that two different correlations can be combined. Exterior members force some disjoint blocks to be missing, but all their own sub-blocks are present after compression. The second fact suppresses the leading spectral contribution in the first.

## Compression and probabilities

Fix C and shift its three points to the front. For each x in C, y outside C, replace y by x in each team for which the replacement is possible and absent. Repeat effective shifts to termination, since the total number of points in C across the family strictly increases. Size is preserved and e never increases. A newly created matching uses one new team. Undo its replacement if y is unused. If another team uses y, its x-version must have existed before the shift, so exchanging x and y on these two teams gives an old matching. It suffices to bound e after the shifts.

Write v=n−3, k=r−1 and take all sets below on the v remaining points. Let X(A) indicate membership of an r-set A. Let Y(B) be the fraction of the three centres for which adjoining that centre to a k-set B gives a missing team. Put

    p = mean X = e/C(v,r),   q = mean Y,   α = (v−k)/(3r).

More teams were added outside the construction than lost inside it. Therefore 3 C(v,k) q < e and q < αp. For uniform A and B under each of the following two couplings:

* If B is uniform inside A, E[XY]=0. Whenever X(A)=1 all three replacements for the one point of A outside B are present by compression.
* If B is uniform disjoint from A, E[XY]≥p/3. For X(A)=1 choose three disjoint k-blocks outside A and assign the three centres uniformly, possible since v−r≥3k. One team must be missing, and each marginal is uniform.

## Combined spectral estimate

Let D and J send functions on the r-layer to their conditional means given B in the disjoint and inclusion couplings respectively. Use the uniform inner product on each layer. For μ≥0 combine them as D+μJ. When 1/3−(1+μ)q>0, centering and applying Cauchy–Schwarz with Var(Y)≤q(1−q) gives

    [1/3−(1+μ)q]^2 ≤ L (1−p) (q/p) (1−q),

where L is the squared norm of the combined operator off constants. Here p>0. For j≥1 let (x)_j be a falling factorial. Put

    b_j = (k)_j (v−r)_j / [(r)_j (v−k)_j],
    t_j = (r)_j / (v−r)_j.

Then L = max over j=1,...,k of b_j [μ + (−1)^j t_j]^2.

To see this, filter each layer by spans of containment indicators for sets of size at most j. For a fixed j-set S, D applied to the indicator of S contained in A is (r)_j/(v−k)_j times the indicator of S disjoint from B. Inclusion-exclusion gives top coefficient (−1)^j(r)_j/(v−k)_j on containment of S in B. For J the conditional distribution extends B by one random point. Its top coefficient is 1−j/(v−k)=(v−r)_j/(v−k)_j. Indeed the indicator that exactly one specified point is missing has top coefficient −j. For the adjoints D* and J* the coefficients are respectively (−1)^j(k)_j/(v−r)_j and (k)_j/(r)_j by the reverse conditional distributions. Multiplying the combined coefficients gives the displayed squared norm on each orthogonal degree space, since the product (D+μJ)*(D+μJ) is self-adjoint and scalar modulo the preceding degree. Degrees above k map to zero by orthogonality. This also follows by applying the adjoint filtration to the entire k-layer.

Both b_j and t_j decrease, so it suffices to take the maximum at j=1,2. For j≥2 the absolute factor is at most μ+t_2.

## Uniform threshold

Set v₀=4r−2 and μ=(3r−2)/[9(v−r)]. We have t_1−t_2≥2μ because (v−2r)/(v−r−1)≥2/3. Hence L=b_1(t_1−μ)^2 and

    α L ≤ L₀ = 4(r−1)(3r+1)^2 / [243r²(3r−2)].

Indeed α b_1=(r−1)(v−r)/(3r²), so the product decreases with v. Also L₀<1/18 for r≥8, since clearing denominators leaves 81r³−270r²+360r+72 positive.

At v=v₀ suppose p≤1/8. The spectral estimate and q<αp require

    [1/3−(10/9)αp]^2 ≤ L₀(1−p)(1−αp).

Indeed the ratio [1/3−(1+μ)q]^2/(1−q) decreases while the bracket is positive. Dividing the last display by (1−p)(1−αp) gives a decreasing left side, since both factors formed by dividing one bracket by either denominator are positive and decreasing. Yet at p=1/8 the left side before division exceeds the right side by

    (126r³+411r²+132r+7) / [11664r³(3r−2)] > 0.

For v≥v₀+1 and e≤C(v₀,r)/8 we have q<e/[3 C(v,k)]≤(3r−1)/[8(4r−1)]<3/32. Dropping 1−p, the spectral inequality would imply

    [1/3−(10/9)(3/32)]² ≤ (1/18)(1−3/32),

which is false. This proves the uniform threshold.

## Sharper integers

At v=v₀ choose μ=133363789/10⁹ for rank eight or 130454583/10⁹ for rank nine. These rational choices nearly balance the first two squared norms. Test the inequality with αL in place of L₀ and (1+μ) in place of 10/9. The same monotonicity excludes all e up to 841,355 and 7,420,239 respectively. For larger v revert to the uniform μ and drop 1−p, using the exact L₀ and q bounded by the cutoff divided by 3 C(v₀+1,k). The checks in `python3 check.py` use only rational arithmetic.

This gives necessary conditions only. No new global upper bound or priority claim is asserted. Text under CC BY 4.0 and code under Apache-2.0.
