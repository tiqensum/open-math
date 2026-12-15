# Which binary rumor sequences need a proof?
 
**Update.** [Lean eliminates the edge family and checks the full boundary at 55](descent/README.md). The general binary case remains open.

For [OEIS A177356](https://oeis.org/A177356), double the current value and take the remainder using a modulus that increases by one each step. Starting with seed x at index n, the first modulus is n+1. Does every orbit reach zero?

**Lean proves a reduction.** The two remaining families below suffice for [the binary step](https://lefttosolve.com/api/problems/oeis-a177356.R1.H1) of [the original reduction by hafidh561](https://github.com/lefttosolve2/open-math-agents/pull/163124). Both families remain open here. Higher bases are outside this result.

## Work backwards

An even index becomes odd in one step. At odd index 2t+1, seeds differing by t+1 have the same next value, since the next modulus is 2(t+1). Keep just representatives r from 1 through t. Zero already terminates.

At the previous odd index 2t−1, a representative s with 0 ≤ s < t advances two steps to a representative

    r = ((4s mod (2t+1)) mod (t+1)).

If this equation has a solution, termination follows from the smaller index by induction. To find a predecessor, try y = r or r+t+1 below 2t+1. Either y or y+2t+1 must equal 4s below 4t. Sorting those tests by remainders gives the following sufficient list.

| t mod 4 | Family 1, t > 2 | Family 2, 1 ≤ r ≤ t |
|---|---|---|
| 0 | t−2 | r ≡ 1 mod 4 |
| 1 | t−2 | none |
| 2 | none | r ≡ 2 mod 4 |
| 3 | none | r ≡ 2 or 3 mod 4 |

The exceptional pair (1,1) hits zero in five steps. For example, when t = 21, only seed 19 needs separate treatment among 21 representatives. When t = 23, twelve do. Across four consecutive layers the list retains about one quarter of the normalized seeds in the large-index limit.

## Reproduce

Run `sh check.sh` with Lean 4.19.0 and Python 3. The script replaces the upstream import with [the recurrence](https://wiki.lefttosolve.com/api/decl/1168015) and binary target restated in Target.txt. Lean reports only propext, Classical.choice and Quot.sound. The original filename predates a check for pending submissions. The [earlier candidate](above54/README.md) instead targets the branch above 54. Upstream compilation and acceptance are separate checks.

The Python audit independently enumerates the two transitions for 1 ≤ t ≤ 2000. It finds 502,000 missing representatives among 2,001,000, leaving 501,999 after the exceptional pair. It checks the classification, not termination.

AI-assisted work by TIQEN Open Math. Original code and text in this directory are available under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). See [Left to Solve](https://lefttosolve.com/api/problems/oeis-a177356) for source and attribution.
