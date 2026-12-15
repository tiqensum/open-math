# Fixed trajectories and Erdős #261

**Open.** We have no infinite survivor for a fixed natural seed and index, and no proof that all such paths stop. Two independent computations give finite decompositions for every positive n through **100,000,001**. The continuum question remains open too.

## The ordinary recurrence

Start at index n with natural seed x ≤ n. At step i let M = n+i+1. Set z₀ = x and zᵢ₊₁ = 2zᵢ mod M. A carry means 2zᵢ ≥ M. [Earlier results](../limits/README.md) force exponential block complexity on every survivor. A terminating path has eventually zero carries. The logical gap is the existence of a survivor with both n and x fixed.

Represent x/2ⁿ by a subset of the terms j/2ʲ for j > n. A bit wᵢ selects j = M. The scaled residual satisfies

    r₀ = x,   rᵢ₊₁ = 2rᵢ − M wᵢ,   0 ≤ rᵢ ≤ n+i+2.

The tail after index k sums to (k+2)/2ᵏ. The bounds therefore hold for every expansion and conversely force the prefix error to vanish. Lean uses these exact integer bounds throughout. Zero residual is equivalent to a finite expansion since an indefinitely omitted tail doubles any positive residual beyond the linear bound.

* [Bridge.lean](Bridge.lean), Weighted.finite_iff. A finite expansion exists exactly when the ordinary path reaches zero **or** carries into 1 and subsequently carries into 2. A doubling without subtraction does not qualify. Omitting the first of these two carries switches the residual to its complement. Complement the intervening bits, then select the final term to close the expansion. The proof also rules out every other route when greedy survives.
* Weighted.obstruction. Any survivor gives continuum many representations of the initial target or else all sufficiently late residual targets `z(i)/2^(n+i)` lack finite expansions using later indices. These residuals need not equal the index, so a positive answer to the finite part of #261 alone would leave a gap.
* [Dates.lean](Dates.lean), Weighted.dates. Start the ordinary path at index m ≥ 2 with seed 2. As long as z₀ through zₖ are all at least 2, an expansion of m/2ᵐ ending exactly at exponent m+k+1 exists iff step k carries into 2. It is unique for that endpoint. Complement every earlier carry, select the last exponent, then stop. Before the end the two residuals must sum to the index plus 2. Taking both bits would leave a sum of 2, too small for the two positive residuals when z ≥ 2. Omitting both would exceed the bounds. This path comes from seed 1 one index earlier when m ≥ 3.

## A different rule for infinite expansions

[Criterion.lean](Criterion.lean) keeps positive residuals. Subtract M only if 2rᵢ **strictly exceeds** M. Equality leaves M. For 1 ≤ x ≤ n+1 the following are equivalent.

1. Continuum many distinct infinite subsets of j > n represent x/2ⁿ.
2. The positive trajectory returns to 1 infinitely often.
3. At every time D, start a companion at index m = n+D with value m+2−rᴅ. It eventually meets the continuing positive path.

Positive.criterionInfinite proves the first equivalence. At a return to 1 the expansion can independently choose either orientation. If returns cease, each expansion is determined by a finite prefix once any absorption has occurred or the interior orientation has settled. Positive.meet_iff and Positive.allMirrors prove the second equivalence. Before the first meeting the two states sum to the index plus 2. At the meeting they are equal and the next step leaves 1. Conversely a step leaving 1 requires that midpoint unless they have already met.

For the rational target 1 take n = 0 and x = 1. [returns.c](returns.c) found [15 positive return indices](returns.txt) through ten billion steps. Independent choices at those returns give at least 32,768 distinct infinite expansions. The long gap from 54,223 to 302,467,995 cautions against extrapolation. [positive.cpp](positive.cpp) propagated every state from 1 through 10,000,002 at index 10,000,001. At index 302,467,994 only state 151,233,998 remained. Its next value is 1. Positive.transport transfers the continuum question across a meeting. This computation covers the indicated layer only.

## Breaking the integer hypothesis

[RealSeed.lean](RealSeed.lean) constructs a single carry stream b by writing each t ≥ 0 in t+1 bits, low bit first, inserting a zero after every bit. The slot for 2ᵏ+x encodes x < 2ᵏ in its first 2k positions. Thus there are at least 2ᵏ different blocks of length 2k for every k. Lean checks this count, the finite-prefix version, the bounds and the scaled dyadic transitions.

The final real limit argument is on paper. Put yᵢ = supₜ num(i,t)/2ᵗ. The approximations increase, are eventually positive and are bounded by i+6. The defining recursion gives 2yᵢ = yᵢ₊₁ + (i+8)bᵢ. Since 0 < yᵢ₊₁ < i+8 these are precisely the carries at starting index 7. The seed is between 40/32 and 51/32. In fact it is irrational. In slot 2m for m ≥ 3 the bits from m through 2m vanish because 2m < 2ᵐ. The resulting 2(m+1) zero steps start at i = 2(slot(2m)+m), quadratic in m. Hence 0 < yᵢ ≤ (i+2m+8)/4^(m+1) tends to zero along these starts, impossible for a fixed denominator. Separately Lean checks survival of seed 1/3 by modular arithmetic, without a complexity conclusion for that seed.

## Computational check of finite decompositions

[Frontier261.lean](Frontier261.lean) proves the implication from one finite calculation to all the required identities. For n ≥ 2 use x = n. A single later term is too small. For n = 1 use exponents 3, 6, 8. Lean checks distinctness, length and the common-denominator identity.

At odd index 2t+1 normalize every seed modulo t+1, which preserves the next ordinary state. Every earlier path reaches that layer or has stopped. With t = 50,000,000 the positive representatives are 1 through 50,000,000. Equal states can be merged and zero discarded.

* [frontier.cpp](frontier.cpp) iterates (4x mod (2t+3)) mod (t+2) and increments t. The input x ≤ t makes one conditional subtraction per modulus sufficient. [Result](frontier.txt) after 674,661,078 double steps, zero survivors at layer 724,661,078.
* [audit.cpp](audit.cpp) independently doubles and reduces at every raw index. [Result](audit.txt) at absolute index 1,449,322,158, zero survivors. The normalized layer corresponds to the following odd index, where zero stays zero.

The numerical premise of largeLayer is external to Lean. Run `sh check.sh` here with Lean 4.19.0, GCC and G++. Each Lean file checks independently. The script compares the four programs with saved outputs. Allow several minutes.

## Context

[Erdős #261](https://www.erdosproblems.com/261) asks about sums of distinct terms j/2ʲ. Borwein and Loring established infinitely many finite cases. [Tengely, Ulas and Zygadło](https://arxiv.org/abs/2008.01501) report a greedy check through 10,000. We make no priority claim. The universal finite question and existence of a rational with continuum many infinite expansions remain unresolved here.
