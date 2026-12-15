# Counting disjoint pairs of missing teams

This sharpens the [core exclusion](../core/README.md). Retain its notation. Consider a family F of r-sets on n players with no four disjoint members. Suppose r≥8, n≥4r+1 and |F|>C(n,r)−C(n−3,r). Then **more than 15%** of the possible teams in every group of 4r−1 players are missing. For two ranks we obtain stronger integer bounds.

| Team size | Group size | Minimum missing inside | Minimum touching either of the two outsiders when n=4r+1 |
|---|---|---|---|
| 8 | 31 | 1,266,621 | 1,409,128 |
| 9 | 35 | 11,260,960 | 12,605,865 |

These conditions do not rule out all counterexamples.

## 1. The extra constraint

Fix the group of m=4r−1 players. Let f indicate missing r-sets inside the group, let K=C(m,r), and let q=h/K be the missing fraction. Its variance V=q(1−q) is the sum of squared norms on all nonconstant orthogonal levels from the core note. Write X for the squared norm on level one alone.

For two uniformly random disjoint r-sets A and A' within the group, the probability both are missing cannot be negative. The conditional averaging operator for this pair is self-adjoint. The inclusion-exclusion proof in the core note gives eigenvalue (−1)^j (r)_j/(m−r)_j on level j, where the products are falling factorials. Put b=r/(m−r) and c=b(r−1)/(m−r−1). The level-one eigenvalue is −b, and every higher eigenvalue is at most c. Thus

    0 ≤ E[f(A) f(A')] ≤ q² − bX + c(V−X),
    X ≤ (q²+cV)/(b+c).

Now fix any nonempty choice of i outsiders, and let k=r−i. Write p for the density of admitted completions on k players inside the group. If k=0 and q<1/3, then p=0 by the three-block argument. For k≥1 define

    L = rk/[(m−r)(m−k)],
    L₂ = L(r−1)(k−1)/[(m−r−1)(m−k−1)].

The squared singular values of averaging the missing indicator over r-sets avoiding a random k-set are L on level one and at most L₂ above it. Consequently its variance is bounded by

    L X + L₂(V−X) ≤ W = L₂ V + (L−L₂)(q²+cV)/(b+c)
      = kq [r(r−1)+q(8r²−5r+1−k(3r−1))] / [(3r−1)(4r−2−k)(4r−1−k)].

As in section 1 of the core note, every successful completion forces conditional missing density at least 1/3. Cauchy–Schwarz now gives p²(1−3q)² ≤ 9 p(1−p) W when q<1/3. Therefore

    p ≤ F_i(q) = 9W / [(1−3q)² + 9W].

Write 9W=q(a+dq) using the last expression for W. Both coefficients are nonnegative since k≤r−1. For 0<t≤1/6 we have (t²+ct(1−t))/(b+c) ≤ t(1−t), since t/(1−t)≤1/5≤b. Hence a+dt ≤ 9L(1−t) ≤ 1, as 9L≤3(r−1)/(3r−1). These are the hypotheses of the density chord comparison. For 0≤q≤t,

    F_i(q) ≤ (q/t) F_i(t).

Indeed (a+dq) is increasing while (1−3q)²+q(a+dq) is decreasing on this interval, since its derivative is at most −3+2.

## 2. Two outsiders

With n=m+2 the necessary inequality for a strict improvement is

    δ+q < (2/3)F₁(q) + [(r−1)/(3(3r+1))] F₂(q),
    δ=(r−2)(r−1)/[3(3r+1)(4r−1)].

Set t=3/20. The left side minus the right side at t has denominator

    60(4r−1)(351r²−312r+82)(702r³−378r²+52r+27)

and numerator with coefficients in **ascending** powers of r−8

    219359368500, 147194741440, 40144679673, 5638351154,
    422391690, 15415416, 193752.

All are positive. To reproduce this expansion, the simplified fractions at t are

    F₁(t)=9(r−1)(35r−23)/[4(351r²−312r+82)],
    F₂(t)=9(r−2)(35r²−14r−3)/[2(702r³−378r²+52r+27)].

Multiplying the claimed identity through by the displayed denominator and by 3r+1 clears all fractions and leaves a polynomial of degree at most seven. The attached checker tests eight distinct integer ranks exactly. By the chord comparison and δ>0 the necessary inequality fails throughout 0≤q≤t.

For the integer claims put E=C(m+2,r)−C(m−1,r)+1−K, and U_i(h)=C(m,r−i) F_i(h/K). At rank eight set H=1,266,619 and at rank nine set H=11,260,958. Direct evaluation gives 2U₁(H)+U₂(H)<E+H in both cases. The chord comparison with t=H/K excludes all h≤H. At h=H+1, rounding down each of the three counts separately still gives fewer than E+h teams. At H+2 the rounded test alone no longer yields a contradiction. This gives the table.

## 3. Extending to larger n

The proof in section 3 of the core note applies with the following adjusted constants. For q≤1/6, evaluate W/q at t=1/6 using its affine extension at zero. We have L₂/L≤1/9 since k≤r−1, b≥1/3 and c≤1/9. In particular (1+5c)/(6(b+c)) ≤ 7/12 by substituting b=1/3 and maximizing at c=1/9. Hence

    W/q ≤ L [5/54 + 7/12],
    F_i(q) ≤ (2/3)(24/23)(5/54+7/12) k/r < 0.48 k/r,

using 9L≤(24/23) k/r and q/(1−3q)²≤2/3. In a base of 4r+1 players the fraction of l-sets meeting a fixed triple is at least

    [3l/(4r+1)] [1−(l−1)/(4r)] ≥ (18/33) l/r

by the first two inclusion-exclusion terms, for 1≤l≤r. For each fixed nonempty set of extra players beyond the base, the remaining l places require at most l core players. Thus the fraction of allowed completions is at most 0.48 l/r, which suffices. When l=0 both counts are zero.

Run `python3 check.py` with assertions enabled. The spectral and combinatorial reasoning remains a written proof. AI-assisted working result, independent review pending. Code under Apache-2.0, text under CC BY 4.0.

Run `isabelle build -D .` from this directory with Isabelle2026 to verify the conditional first-level, variance, density and chord lemmas. Their spectral and sampling hypotheses are justified in the written argument.
