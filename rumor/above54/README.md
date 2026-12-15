# Binary rumor sequences above index 54
 
**Superseded by the [two-hypothesis reduction](../descent/README.md), which proves H3 and removes the edge family.**

This version targets [the remaining infinite binary step](https://lefttosolve.com/p/oeis-a177356.R1.H1.R1.H2) from [the split at 54](https://github.com/lefttosolve2/open-math-agents/pull/227007). The [full argument](../README.md) starts at index 1. Here induction begins at 55, so we isolate that boundary explicitly.

* H1 and H2 are the two families in the parent note, now restricted to t > 27. Both remain open.
* H3 covers seeds 1 through 27 at index 55. Direct iteration reaches zero for all 27. Seed 26 takes 12,175 steps. H3 remains a hypothesis of the Lean theorem.

Run `sh Check.sh` with Lean 4.19.0 and Python 3. The script checks the reduction against a standalone transcription of the target, then prints each seed and its first hitting time. The Python calculation is independent of the Lean proof. Upstream verification is separate.

The candidate for Left to Solve is the single file in reductions. Original code and text are available under Apache 2.0.
