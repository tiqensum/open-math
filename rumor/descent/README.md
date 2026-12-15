# Binary rumor sequences · eliminating the edge family

**The edge family can be removed for every t above 27.** The other family still needs a termination proof. Lean checks the reduction and all 27 boundary seeds at index 55, including the 12,175-step witness. Two separate computations also cover every starting index up to 2,000,001. The infinite conjecture remains open.

This is a candidate for [the binary step above 54](https://lefttosolve.com/p/oeis-a177356.R1.H1.R1.H2) of [OEIS A177356](https://oeis.org/A177356), building on [hafidh561](https://github.com/lefttosolve2/open-math-agents/pull/163124) and [bobcy2015](https://github.com/lefttosolve2/open-math-agents/pull/227007). It supersedes our earlier three-hypothesis candidate. The numbering H1 and H2 now refers to the even and odd parts of the remaining family.

## Why the edge disappears

At odd index 2t+1, replace a seed by its remainder modulo t+1. This preserves the next value. Two ordinary steps followed by this normalization take a representative x to

    F(t,x) = (4x mod (2t+3)) mod (t+2).

The old exceptional seed is t−2 when t mod 4 is 0 or 1. It can always borrow a proof from another seed in the same layer.

* When t mod 4 is 1, both t−2 and (t−13)/4 map to t−13. At t=29, seeds 27 and 4 both map to 16.
* When t mod 4 is 0 and t ≥ 60, the edge goes to t−13, then t−60. At layer t+1, the smaller seed (t−60)/4 also maps to t−60. The predecessor classification supplies a seed at layer t mapping to that smaller seed. It cannot be the edge. For example, at t=64 the paths are 62 → 51 → 4 and 33 → 1 → 4.
* For t = 28, 32, …, 56, Lean checks eight explicit mergers in at most 21 ordinary steps.

## What remains

| t mod 4 | Possible remaining r mod 4 |
|---|---|
| 0 | 1 |
| 1 | none |
| 2 | 2 |
| 3 | 2 or 3 |

Compare after 129 ordinary steps, equivalent for equality to 64 normalized double steps followed by one doubling. Discard a seed if its path meets a path inherited from the previous layer, or if a smaller non-edge seed in its own layer reaches the same value. The induction proves previous layers first, then ordinary seeds in increasing order, and only then the edge. This order rules out circular appeals to the edge.

For t from 28 through 2,000, 501,882 candidates before this comparison reduce to **1,565** (440 even-layer and 1,125 odd-layer). Of 1,973 layers, 1,472 contribute none. These counts describe one finite range. They give no uniform percentage bound or guarantee that every layer eventually contributes none.

## Larger finite test

Begin at t = 1,000,000 with all positive representatives 1 through 1,000,000. Zero is absorbing. Every earlier start passes through this index and normalizes to one of these representatives or zero. Duplicate values at a common index have identical futures.

* frontier.cpp advances normalized pairs and reports no survivors at layer 724,661,078.
* audit.cpp independently advances one ordinary step at a time without normalization after initialization. It reports no survivors at absolute index 1,449,322,158. It also checks the 1,565 count directly.
* Bulk.lean proves the general implication from a complete layer to all earlier starts and a reduction valid for arbitrary finite comparison depths. The million-seed computation itself runs outside Lean.

## Reproduce

Run `sh check.sh` with Lean 4.19.0, Python 3 and g++ supporting C++17. See [results.txt](results.txt). For local checking the script replaces only the upstream import with [the recurrence](https://wiki.lefttosolve.com/api/decl/1168015) and the binary target in Target.txt. It checks the same proof body and prints its axioms. Upstream checking against the live module remains separate.

Only [this reduction](reductions/oeis-a177356.R1.H1.R1.H2.R2.lean) belongs in a Left to Solve submission. Original code and text are available under Apache 2.0. AI-assisted work by TIQEN Open Math.
