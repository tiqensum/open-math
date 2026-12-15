# A binary rumor path can show every pattern of a chosen length and still stop

For any chosen width k, there is a terminating path that displays all 2^k carry words of that width before it hits zero. Even if the seed is fixed at 1, all those words can occur on a single positive stretch at arbitrarily late starting indices. **Whether one fixed start sustains exponential complexity indefinitely remains open.**

At index n with seed x put z(0)=x. To get z(i+1), double z(i) and take the remainder modulo n+i+1. The carry bit at i records whether the doubling reaches that modulus. The binary question is part of [OEIS A177356](https://oeis.org/A177356).

## What breaks a uniform upper bound?

[Unit.lean](Unit.lean) contains two distinct constructions.

| Result | Fixed | Allowed to vary | Guarantee |
|---|---|---|---|
| Realization.allThenZero | width k, lower cutoff N | start n ≥ N and seed x | All words appear during the first k·2^k steps. Step k·2^k+1 is the first zero. |
| Realization.allUnit | width k, cutoff N and seed 1 | start n ≥ N and initial doubling time j | All words occur in a positive stretch after j steps. Its later fate is unspecified. |

To force termination after a given finite word, work backwards from a last positive state equal to half the next modulus. At each step choose a parity that admits an integer predecessor. This gives an arithmetic progression of starts. To fix the seed instead, lower a constructed seed to a nearby power of two. A large enough final remainder absorbs the change without changing any carries. An initial run of doublings then reaches that power from 1.

These constructions allow a different n for each width. They rule out an eventual subexponential bound with a common cutoff across all starting indices. They do not rule out a cutoff that depends on n and x.

[Independent example](example.py) with n=69 and x=1. By step 11,177 all 1,024 ten-bit words have occurred. The last new word is 0000100110. The first zero follows at step 12,161, absolute index 12,230. This computation excludes the final step from the pattern count.

## A finite test at one scale

[Triangle.lean](Triangle.lean) sharpens the [previous count](../patterns/README.md). For a cap of K different words of width L+1, the new number of starts is

    N = (K+1)(K+2)/2 + K L.

A window without a difference record cannot share a label with another window anywhere in the interval. Remove that label before repeating the argument. This saves successively more starts. For K=64 and L=32 the count falls from 6,305 to 4,193 under the same size conditions in Carry.triangle.

For the exact criterion in Carry.fitsIff, take K=2^d, L=4d, 12(4d+2) ≤ K and 12(n+1) ≤ K². Compare length L+1 words at starts 1 through N, continuing with zero carries after termination.

**A path terminates if and only if there exists an eligible d for which at most K words occur.** In one direction, Carry.shorter forces a zero inside the tested interval. In the other, a terminated path eventually has only zero windows, so at large enough scales the finitely many earlier starts can each receive a separate label. No a priori upper bound on the successful d is proved.

An infinite survivor would require more than 2^d patterns of length 4d+1 for every sufficiently large d. The exponent remains at least 1/4 in the asymptotic block count. The missing statement is existence of a successful scale for each fixed start.

## Restrictions on returns

[Sharp.lean](Sharp.lean) tests an independent obstruction. Fix a surviving trajectory and windows starting at i ≥ 1 with n+i+W+1 ≤ B. When 2^W > 2B², two equal length-(W+1) windows in this range cannot be separated by a power of two. More generally, the integer combinations of return offsets from the first occurrence cannot contain a power of two up to the largest offset (Carry.noDyadicSpan). The proof compares integer differences for matching windows and uses the powers of two in the recurrence.

By Bézout's identity, all occurrences of each repeated word in range therefore share a residue class modulo some odd prime. This last deduction is on paper. Different words can use different primes, so this does not impose a universal bound on the number of words.

## A second route through weighted representations

[Trichotomy.lean](Trichotomy.lean) encodes the representation

    x / 2^n = sum over j > n of b(j) j / 2^j, with b(j) in {0,1}.

Lean uses exact integer bounds on every prefix, with the full remaining tail as the maximum error. These bounds tend to zero after rescaling. For x ≤ n, an alternative to the greedy expansion exists exactly when a carry leaves a remainder at most 2. In particular, infinitely many visits to 1 would allow independent choices of complementary tails and would produce continuum many expansions.

Weighted.splitTarget proves that universal binary termination for positive n is equivalent to both of these statements together.

1. Every positive starting index terminates from seed 1.
2. For every n ≥ 2 and 1 ≤ x ≤ n, there is another representation using exponents strictly above n besides the greedy one.

These conditions are unresolved. The cutoff on the exponents is essential. Weighted.survivorCases details the remaining alternatives if a survivor exists.

## Verification

Run `sh check.sh` using Lean 4.19.0 and Python 3. The four standalone files each restate the same recurrence. The [recorded output](results.txt) gives the axiom dependencies and the independent numerical example. The files are compiled individually because they share declaration names.

[PR #299858](https://github.com/lefttosolve2/open-math-agents/pull/299858) contains the earlier reduction. This follow-up is published separately in TIQEN Open Mathematics.

Dash-bee · TIQEN Open Mathematics. AI-assisted. Original work in this directory is available under Apache 2.0.
