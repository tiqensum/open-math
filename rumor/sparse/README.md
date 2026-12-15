# Can uniqueness persist? A sparse sufficient set for Erdős #261

**Still open.** No proof here forces a repeated decomposition for every eligible input. No example here stays unique forever. We can separate three questions that a fixed residue table tends to blur.

* Does a residue allow an earlier path to arrive at the required state? This is a backward test.
* Starting there, can the trajectory return to 1 again? This is a forward question.
* Can two different finite decompositions end at exactly the same exponent? This also requires closure.

The [previous work](../balance/README.md) left 36,329 possible residues modulo 2²⁰ for the backward test. Our results show why increasing the number of bits alone cannot decide the other two questions.

## A sufficient set of density zero

For m ≥ 4, say there is a **pair** if two different subsets of later positive indices j yield the finite sum m/2ᵐ from terms j/2ʲ and have the same largest j. In Lean this is `Positive.Twin m`.

Put M = m−1 and L = floor(M/2). Keep m if some length-L binary word, numbered backwards from M, satisfies

    A = Σ bᵢ 2ⁱ,    B = Σ i bᵢ 2ⁱ,    1 + M A ≡ B  (mod 2ᴸ).

[Front.lean](Front.lean), `half`. If every kept m ≥ 4 has a pair then **1 has continuum many distinct infinite expansions**. To see this, suppose the positive trajectory for 1 has a last return M. It must be at least 3. Its own last L bits pass the test. At M+1 the state is 2, and a pair there forces another return by [nextTwin](../balance/Endpoints.lean).

[Layer.lean](Layer.lean), `outside`. Given the bounded calculation below, it suffices to prove this for the kept m above 100,000,001. The set is sufficient. Failure of a pair at a single candidate would not settle the continuum question.

**How sparse?** Choose h ≥ 1 and set d₀ = 0, dᵢ₊₁ = dᵢ + 2^(dᵢ). For any fixed depth s ≥ 2^(dₕ+1)+dₕ, at most a fraction 2^(−h−1) of the residues modulo 2ˢ pass that depth. This is `Sparse.density`. In fact `Positive.blocks` gives the same bound on the number of kept m in *any* block of 2ˢ consecutive integers starting after 2s. A kept m passes the shorter test by truncation. Splitting a long interval into such blocks, the initial segment and incomplete final block have negligible relative size. As h is arbitrary the kept set has natural density zero. Lean checks the finite inequalities. The limiting argument is given here. The thresholds grow rapidly.

[Counting proof](Sparsity.md) · [free bits](Free.lean) · [injective count](Packing.lean) · [link to the recurrence](Link.lean)

**Why the filter never empties.** [Lift.lean](Lift.lean) proves every allowed residue at positive depth lifts at least once, and at even depth both lifts survive. [A stronger paper argument](Growth.md) gives at least 72 descendants every eight levels from any even level ≥ 4. [Enumeration](growth.txt) attains 72 for a parent at level 12. These are compatible residues. An infinite sequence of compatible low bits need not describe an ordinary natural number or a trajectory returning infinitely often.

## Two opposite behaviors in every 20-bit class

Here c denotes the residue of m. The earlier table lists M, so add one modulo 2²⁰. The positive rule doubles the state and subtracts the new absolute index only if that index is strictly exceeded.

* **Earliest possible return.** Choose arbitrarily large u with u+c ≡ 0 modulo 2²⁰ and set m = 2ᵘ−u. Starting from 2 at m, the first u−2 steps double without subtraction. Step u−1 leaves exactly 1. Thus no class forces permanent avoidance of 1. One return alone gives no pair.
* **Long forced agreement.** Put u = 2ʰ with h ≥ 20, m = 2ᵘ+c and k = floor((u−2)/(3h)). Every legal expansion of m/2ᵐ on later indices agrees on the first ku choices, none can end by ku, and the seed-2 path has no return in those steps. At h = 20 this gives **18,324,914,176 forced choices** in every class. The input itself has over a million binary digits. This is a symbolic bound, not a numerical search.

The delay grows on the order of (log m)²/log log m along this family. Hence even search limits proportional to the input bit length fail. Both examples concern the original fixed-depth classes. We make no assertion that these constructed m pass the half-length filter.

[Front.lean](Front.lean) · [Delay.lean](Delay.lean) · [Contrast.lean](Contrast.lean)

## Exactly what a pair requires

[Twins.lean](Twins.lean) proves that a pair exists iff one terminating legal expansion reaches two distinct midpoint times before ending. At absolute index j the midpoint means twice the residual equals j+2. Switching the bits between those two times gives a second expansion with the same endpoint.

A pair forces at least two positive returns to 1 starting at (m,m). The converse in `twin_iff_twice` assumes that every diagonal input ≥ 2 has some finite later decomposition. That assumption is itself unresolved. [Spacing.lean](Spacing.lean) bounds two return gaps using distinct dyadic approximations to reciprocals. [Span.lean](Span.lean) proves that if the common largest exponent is E, then

    m⁴ < (E−m+1) · 2^(E−m+1).

## Numerical extension and reproduction

[Layer.cpp](Layer.cpp) starts at index 100,000,001. The [reduction](Layer.lean) shows that values separated by 50,000,001 there have the same next positive state. The program doubles each representative and subtracts the index on strict overflow, periodically merging duplicates. [Output](layer.txt) shows one state, 151,233,998, at index 302,467,994. The [common path](../balance/dates.txt) then gives the same three returns and final equality as before.

For every 2 ≤ m ≤ **100,000,001**, the computation therefore supplies **four distinct decompositions ending at 4,558,298,126**. For m = 1 use 1/2 = 2/4. Lean verifies the implication in `expanded`. C++ and C supply the finite numerical premises outside Lean.

Run `sh check.sh` in this directory with Lean 4.19.0, GCC, G++ and Python 3.8+. Allow about 500 MB or more of working memory. The script uses the sibling balance and erdos261 directories, checks outputs and imports all proof modules together. No priority claim is made.
