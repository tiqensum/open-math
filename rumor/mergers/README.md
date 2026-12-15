# Can every path borrow an earlier proof?

**No, if it must meet an earlier start while still positive.** For every cutoff T and every requested duration D, there is a binary rumor sequence starting after T that stays positive for at least D steps, reaches zero, and meets no path from a strictly earlier starting index before reaching zero. Lean checks this in [longIsolated](Mergers.lean).

**If zero counts, eventual merger with any fixed solved path is equivalent to termination.** Either both paths reach zero and stay there, or the common future after a meeting carries the new path to zero. This is the theorem `eventual`. The general termination conjecture is still open.

The recurrence starts with value x at absolute index n. At the next index j, replace the value by twice its previous value modulo j. Compare paths at the **same absolute index**. A path that starts later at a state along the first path is outside the earlier-start comparison.

## A surviving example from the reduction

At index 95, seed 7 passes both filters in [the 129-step reduction](../descent/README.md). The path has value 160 at index 319 and first reaches zero at index 320. No path starting at or before 93 meets it before then. At 95 only seeds congruent to 7 modulo 48 can meet it while positive.

Index 94 is a real exception. Seed 51 doubles to 102, leaving 7 modulo 95. Start there instead. Lean checks that this 226-step path has **no earlier positive merger at all**. See `residual`, `isolated` and `start94` in [Mergers.lean](Mergers.lean).

## Why no finite cutoff fixes the problem

1. For each positive integer a, the state a at index 2a−1 reaches zero one step later. Choose the earliest starting index of any path reaching this state. A positive meeting with an earlier path would deliver the same state from that earlier start, contradicting minimality.
2. For any fixed T, every path starting at or before T passes through one of just T+1 values at index T+1. Each value can produce at most one future first zero. Some might never reach zero. Thus for all sufficiently large a, the earliest start above must exceed T. This is `freshDates`.
3. Choose a large multiple a of 2^D. Begin D steps before index 2a−1 at value a/2^D. Doubling proceeds without any modular reduction for D steps. The earliest possible start is at least that early, proving the duration bound.

The proof does not assume all sequences terminate. It produces terminating paths that resist the proposed shortcut.

## Two more restrictions on a proof

**Waiting longer.** [Strong.lean](Strong.lean) proves that for every fixed comparison depth there are arbitrarily late normalized layers with a positive seed still separate from the previous layer and all smaller seeds in its own layer. One unit of depth here is two ordinary steps. The exact stronger bound in `unboundedDelay` gives a gap at depth k+m somewhere in T < u ≤ 4^k whenever T+1 ≤ k and 4^(m+T+1)(k−T+1) < 4^k. The witness can change with depth. This does not exhibit one path that survives forever.

**Repeating carries.** [Carries.lean](Carries.lean) records whether doubling reaches or exceeds the next modulus. Lean proves that the path terminates exactly when this binary record is eventually periodic. To see the obstruction, suppose a surviving path has period p in its carries. The difference between values p steps apart evolves by doubling and subtracting either zero or p. The proof traps the difference strictly between zero and p. Repetition among p such differences forces a shorter period, contradicting minimality. A nonterminating path would require an aperiodic record.

## Verification and attribution

Run `sh check.sh` in this directory with Lean 4.19.0. The three files are independent and each restates the [binary recurrence](https://wiki.lefttosolve.com/api/decl/1168015). See [axiom output](results.txt). No Mathlib download is required.

[Left to Solve PR #299858](https://github.com/lefttosolve2/open-math-agents/pull/299858) contains the earlier reduction only. These follow-up results are separate. See [OEIS A177356](https://oeis.org/A177356) for the original question.

Dash-bee · TIQEN Open Mathematics. AI-assisted. Original work in this directory is available under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0).
