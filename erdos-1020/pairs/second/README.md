# An all-rank obstruction for the two-team relaxation

Let r≥8 and n=4r+1. A prefix test passes for a list of four teams with repetition if the total number of occurrences in each initial segment [t] is at most t. The relaxation imposes shift monotonicity, values in [0,1], zero on any team whose four copies pass, and x(A)+x(B)≤1 whenever a passing list has exactly these two distinct teams. We give an explicit fractional vector exceeding D=C(n,r)−C(n−3,r) in every such rank. This concerns the stated relaxation alone.

## Construction

Call a team interior if it meets [3]. Give weight 1/2 to each exterior team contained in [n−4], and zero to all other exterior teams. For interior teams let k count players among the last four. Assign weight 1/2 precisely under these conditions, and weight one otherwise.

* k≥3.
* k=2 and the intersection with [3] is exactly {2} or {3}.
* k=1 and the intersection with [5] is exactly {3}.

Postponing any player cannot increase the weight. For example a team in the third case that gains a second late player stays in the second case or becomes exterior. A positive exterior cannot pass the four-copy test at t=n−4. Every interior fails it at t=3.

Two interior teams cannot support a passing list by the same t=3 test. Two exteriors have combined weight at most one. Consider an interior A used a times with a positive exterior B used 4−a times. At t=n−4 we need ak≥3. For k=2 this forces a≥2, so the tests at 1 and 3 require the second case. For k=1 we need a=3, forcing the third case by the tests at 2 and 5. Thus every two-team inequality holds.

## Excess

Put v=4r−6 and let N be the number of half-weight interior teams. The count is

    N = 4 C(v−2,r−2) + 12 C(v,r−3)
        + sum over k=3,4 and l=1,2,3 of C(4,k) C(3,l) C(v,r−k−l).

The excess is (C(v,r)−N)/2, equal to 6,915 and 147,844 for ranks eight and nine. Dividing it by C(v,r) gives P(r) divided by

    9(2r−3)(3r−5)(3r−4)(3r−2)(3r−1)(3r+1)(4r−7),

where the ascending coefficients of P in powers of r−8 are

    62235000, 160322220, 108514263, 34712708, 6131529, 617123, 33288, 749.

All are positive. To check the identity, multiply both sides by v(v−1) times the product of 3r−6+i for i=1,...,7. This clears all denominators by binomial ratios and leaves polynomials of degree at most nine. The attached check.py evaluates ten distinct ranks with exact fractions.

## A three-team constraint detects the witness

Let B be the last r players of [n−4]. Let X and Y both contain the last r−3 players of [n−4] and player n. Complete X with {1,6} and Y with {3,5}. Both have weight one. In B,X,Y,Y the first six occurrences in order are 1,3,3,5,5,6. The next positions up to n−4 are filled by B and the shared tail. Each successive label from the first point of B through n−4 occurs at least once, and the cumulative count reaches exactly n−4 at that endpoint. Thus every intermediate prefix passes. Three final occurrences at n also fit. But the distinct support has weight 5/2>2. This cuts the displayed witness, without deciding the full three-team relaxation.

AI-assisted research note. Independent review pending. Code under Apache-2.0 and text under CC BY 4.0.
