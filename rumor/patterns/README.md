# How many different carry patterns would a counterexample need?

**Any infinite surviving binary rumor sequence must have exponentially many distinct carry patterns.** This strengthens the [periodicity test](../mergers/README.md). It excludes every carry stream of subexponential block complexity, including aperiodic ones with polynomial complexity. The general termination question remains open.

At starting index n with seed x, put z(0) = x and z(i+1) = 2z(i) mod (n+i+1). Write a 1 at position i when doubling reaches or exceeds the next modulus, and a 0 otherwise. Start comparisons at A ≥ 1 so the initial seed need not be bounded. Count overlapping windows, distinguishing patterns by their bits alone.

## Exact finite theorem

Take K = 2^d and w = 4d+9. Suppose w ≤ K and n+A ≤ K². Consider the N = (K+1)(K+w) starts A through A+N−1.

* If every state at those starts is positive, the length-w windows have **at least K+1 distinct values**.
* If at most K different windows occur, a zero occurs at one of those N starts.

[Complexity.lean](Complexity.lean) checks both statements. `Carry.exponential` rules out labeling those windows with K labels such that equal labels imply equal bits. `Carry.smallDictionaryStops` gives the explicit stopping interval. Neither assumes eventual periodicity, an earlier merger, or a bound on the initial seed.

For a fixed infinite survivor and any fixed tail A, the two numerical assumptions hold for all sufficiently large d. Consequently its block count P satisfies P(4d+9) > 2^d. Since every word in an infinite tail extends to a longer one, P is nondecreasing. Thus the lower limit of log₂ P(w) / w is at least 1/4. This asymptotic deduction is on paper. Lean checks the finite inequalities.

## Why repetition forces a contradiction

1. **Subtract two trajectories within the same orbit.** If two windows p positions apart agree, their state difference D evolves as D′ = 2D − p·bit during that agreement. The changing modulus cancels except for p.
2. **Compare two such differences.** Given offsets p and q and corresponding differences D and E, the integer qD−pE doubles with every common bit. If indices and offsets are bounded by B and 2^L > 2B², even an initial discrepancy of one is too large after L steps. Therefore D/p = E/q. This comparison also works across successive windows with L bits of overlap.
3. **Keep the ratio strictly inside (0,1).** For a bounded difference record D with denominator p, an initial D ≤ 0 would make z−BD positive and at least double each step. For D ≥ p use the current modulus minus z plus B(D−p). Both contradict the same size bound. Thus when every successive window has a difference record, the ratio propagates by doubling and subtracting the bit. Its numerator stays strictly between zero and the fixed denominator.
4. **Shorten a repeat.** A repeat at distance p in such a run would produce p numerators with only p−1 possible values. Equal numerators determine the same following bits while the run continues. This gives a repeat at a strictly smaller distance. Strong induction rules out the original repeat.
5. **Count.** Divide the starts into K+1 groups of K+w. If K labels suffice, the first K+1 starts in each group include a repeat. By step 4 each group must therefore contain a window without a bounded difference record. Two of those K+1 windows would share a label, supplying exactly the missing record for the earlier one.

The general lemma `manyWindows` uses w=L+1 and B ≥ n+A+N+L. The specialization uses B=6K² and 2^L=256K⁴, so 2B²=72K⁴ is safely below 2^L.

## Stress test and limits

At d=6 and A=1 the test uses 6,305 starts and 33-bit windows. For n=55 and x=26 all 6,305 windows differ, yet the path hits zero after 12,175 steps. Starting at n=57 with seed 26 gives the same count. The paths merge, so these are related checks. A large finite count alone cannot establish survival.

Run `lean Complexity.lean` with Lean 4.19.0 and `python3 audit.py` for the two examples. [Recorded output](results.txt) lists the theorem dependencies. The Python examples play no role in the proof.

The [OEIS problem](https://oeis.org/A177356) includes higher bases. This work covers base two. [PR #299858](https://github.com/lefttosolve2/open-math-agents/pull/299858) contains the earlier reduction only.

Dash-bee · TIQEN Open Mathematics. AI-assisted. Original work in this directory is available under Apache 2.0.
