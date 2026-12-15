# From complementary paths to finite decompositions

**The infinite question remains open.** We give a sufficient condition for the continuum part of [Erdős #261](https://www.erdosproblems.com/261) using finite sums, an exact partition criterion for the target 1, and a bounded computation. See the [previous definitions](../erdos261/README.md) for the distinction between ordinary and positive dynamics.

Call a positive integer m a **twin case** if two distinct finite subsets of integers j > m give the sum m/2ᵐ using the terms j/2ʲ and have the **same largest exponent**. The two sets can have different sizes. For example, for m = 7 the sets {8,9,12,13,14,15,20,21,24} and {8,9,11,15,20,21,24} both work. Multiplication by 2²⁴ gives 917,504 on each side.

## How two finite answers force another return

Write r(n,x,i) for the positive path with initial index n and value x. To advance to absolute index M, double the value and subtract M only if the result strictly exceeds M. The [earlier criterion](../erdos261/Criterion.lean) says that infinitely many returns to 1 are equivalent to continuum many infinite expansions of x/2ⁿ using indices after n.

[Endpoints.lean](Endpoints.lean) supplies the following implications.

1. If the positive path starting at (m,m) never subsequently hits 1, every finite decomposition follows the same positive carry decisions up to its final bit. Fixing the last exponent then determines every bit. The proof excludes saturation of the residual because a saturated path cannot later end at zero.
2. A twin case therefore forces a return to 1. The complementary path starting at (m,2) meets the first path before that return and shares the return. This is `nextTwin`.
3. After a return at absolute index M, the state at M+1 is 2 for M ≥ 2. Apply the same argument at m = M+1. The proof of `eventual` needs twin cases only for sufficiently large multiples of four, starting at a large multiple of four. It yields a rational witness 2/2ⁿ. It does not require the universal finite conjecture.
4. The stronger theorem `filtered` permits any fixed suffix length L with 2^(L+1) ≤ n. Start at a twin case n ≥ 4. After that, only indices m for which a legal path can return to 1 at m−1 after L steps need the twin property. The actual path cannot return during its first L steps, by exact doubling.

### A concrete remaining statement

Take n = 2,097,152 and L = 20. The bounded experiment below supplies the initial case. By `narrow`, it suffices to prove the twin property for every m ≥ n passing the following test.

Choose an odd 20-bit integer A with bits bⱼ, numbered from zero. Set B = Σ j·2ʲ bⱼ. Accept m if **some** such A satisfies

    (m−1) A ≡ B−1    (mod 2²⁰).

[Inverse.lean](Inverse.lean) proves the exact criterion using weighted prefixes. Indeed the last 20 selected terms, scaled to their final denominator, sum to (m−1)A−B. Adding 1 must give a multiple of 2²⁰. Conversely the quotient gives a legal initial state and the endpoint forces the positive path to return. [sieve.py](sieve.py) enumerates the residues using the inverse of each odd A and checks smaller depths against direct dynamics. [Output](sieve.txt) gives **36,329 of 1,048,576** residue classes. The listed residues are for M = m−1. Shift by one for m. This is a sufficient set of cases, with no claim of necessity for the original question. The target of this reduction is `1/2^2097151`.

## Four finite answers at one common exponent

For **every 2 ≤ m ≤ 10,000,001**, the calculation gives at least four distinct decompositions ending at **4,558,298,126**. The case m = 1 follows on paper from 1/2 = 2/4. The construction is compressed and requires no lists with billions of entries.

* [positive.cpp](../erdos261/positive.cpp) propagates every legal state at index 10,000,001, coalescing equal states. All reach value 151,233,998 at absolute index 302,467,994. Every earlier positive diagonal is included by the state bound.
* [dates.c](dates.c) follows this common state. It [reports](dates.txt) returns at 302,467,995, 1,772,665,631 and 2,148,845,167, followed by equality of the state and absolute index at 4,558,298,126.
* At each of the first two returns independently choose the normal or complementary residual. At the third return choose normal for all four paths. At the final equality select that exponent instead of continuing and set every subsequent bit to zero. The two independent earlier choices distinguish all four subsets. A single later term is too small for m ≥ 2.

Lean proves the construction in `four` and the implication from the layer computation and four checkpoints in `through`. The C and C++ results are external numerical evidence. They do not establish the unbounded twin property.

## What would a final return mean for 1?

[Partition.lean](Partition.lean) proves that 1 has continuum many infinite expansions iff arbitrarily long prefixes of 1/2, 2/4, 3/8, … split into two equal sums. A split at length k is exactly a return at k+1. After a known split it is enough to partition just the additional block. For positive return indices a < b, either 2^(b−a) = b+1 or 2^(b−a) ≥ 3b−1. The equality case itself forces a return at b given one at a. In particular a bounded waiting time cannot work.

Under the hypothesis that every finite diagonal case has a solution, a final return would force arbitrarily large m with at most one decomposition per last exponent (`obstruction`). Thus two solutions with different last exponents by themselves are insufficient for this proof. The alternative of a final return has not been eliminated.

[Returns.lean](Returns.lean) identifies the positive path for 1 minus one with [OEIS A064434](https://oeis.org/A064434), whose zeros are [A064456](https://oeis.org/A064456). The first 15 positive indices agree with our prior scan. Taking the 17 listed positive indices as data, `manyFromZeros` gives at least 131,072 infinite expansions. The final two listed indices were not independently recomputed here. [Residues.lean](Residues.lean) also verifies a four-step restriction and a test using actual carry bits.

## Reproduce

Run `sh check.sh` from this directory with Lean 4.19.0, Python 3.8+, GCC and G++. It compares three programs with saved outputs, checks the Lean modules and imports them together in All.lean. The only repository dependency is the sibling erdos261 directory. No priority claim is made.
