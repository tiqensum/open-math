# A packing bound for any number of forbidden teams

Tiqen Open Math • working note • AI-assisted • 15 December 2026

Let r,s ≥ 2 and n ≥ (s+1)r. Suppose a family of r-sets has no s+1 disjoint members and beats the size of all teams meeting a fixed s-set C. For every such C let e count members avoiding C, and h count missing teams meeting C. Then e>h. The following bound measures how far a counterexample must be from the cover construction. It does not settle the conjecture.

## Statement

Choose 1 ≤ d ≤ r. Write N=n−s−r, and let

    M = binom(N,r−1)
    I = binom(N−d,r−1)
    V = sum for 0 ≤ j < d of binom(r,j) binom(N,j).

Whenever V<M, take any integer T≥2 satisfying s(T−2)I ≤ 2(M−V). Then

    e > T M − s binom(T,2) I.

## Why it works

For each exterior team E avoiding C, use the N players outside E and C. Sample s disjoint blocks of size r−1 uniformly and assign each to a different centre in C. There is room since N≥s(r−1). At least one team must be missing, else E completes a matching. Uniform marginals give at least M missing teams with exactly one centre and remaining players outside E. In particular e>M.

The number of potential exterior teams at replacement distance below d from E is V. Thus e>(t−1)V lets us choose t exteriors greedily with all distances at least d. Two corresponding pools have at most N−d players in common. At most sI missing teams were counted in both. Subtracting all pair overlaps gives h≥tM−s binom(t,2) I. For a team counted b times this subtraction leaves b−binom(b,2)≤1, even when it occurs in many pools.

Now increase t one at a time. For t≤T−1 the last lower bound is at least tV, so e>tV lets us take the next step. At T the displayed claim follows.

## Growth for four forbidden teams

For s=3, n=4r+1 take d=floor(2r/5). The fraction I/M is at most ((2r−1)/(3r−2))^d, by multiplying the d ratios of successive binomial coefficients. Meanwhile V/M tends to zero. Indeed the binomial expansions at x=2/3 and y=2/13 give

    V ≤ (1+x)^r (1+y)^(3r) (xy)^(−2r/5) < 6.37^r.

This follows by retaining the equal-index terms with j<d, whose weights (xy)^j are at least (xy)^(2r/5). The modal probability for a binomial variable with 3r−3 trials and success probability 1/3 gives M≥(27/4)^(r−1)/(3r−2).

For large r we can therefore take T=1+floor(M/(3I)), yielding e> M²/(6I). This grows exponentially relative to the one-pool bound M. It still leaves a gap to the total number of possible exterior teams.

## Exact examples

The script optimizes the displayed lower bound over d, retaining M as a fallback. For s=3 and n=4r+1 it gives the following weaker rounded inequalities.

| r | d | T | Necessary condition |
|---|---|---|---|
| 15 | 7 | 7 | e>3M |
| 20 | 9 | 17 | e>8M |
| 30 | 13 | 99 | e>49M |
| 50 | 22 | 5,589 | e>2,794M |

Run `python3 packing.py`. The sharper low-rank arguments are in [the main note](../README.md). Run `lean Packing.lean` for the arithmetic induction at s=3, conditional on the greedy selection and overlap inequality. The counting argument and asymptotic estimate above are outside Lean. No priority claim is made.

Code under Apache-2.0 and text under CC BY 4.0.
