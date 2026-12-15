# Trace averaging and a fractional obstruction

Research note. AI-assisted, independent review pending. The obstruction concerns only the relaxation described below.

## The averaging inequality

On 4r+1 players distinguish any five, for example the first three and the last two. Call a team's exact intersection with these five its trace. For each trace S let p(S) denote the fraction of (r−|S|)-sets of the remaining players that complete S to a member of the family.

Take four pairwise disjoint traces with total size at least four. Each has size at most r. Then

    p(A) + p(B) + p(C) + p(D) ≤ 3.

Indeed, the four remaining blocks need at most 4r−4 places. Deal them consecutively in a uniformly random order of the remaining players. Each resulting team has its specified trace and the teams are disjoint. At most three can belong to the family, so averaging proves the claim. Empty traces may repeat.

Run `lean Trace.lean` with Lean 4.19.0. The theorem trace_inequality proves the count version for any finite list of complete orders invariant in multiplicity under rotations. The no-four property is encoded directly using concatenated lists with no repeated labels. For the application, take all permutations and use membership independent of ordering within a team. Rotations permute this list of orders bijectively. A specified k-set occurs as the first block in k! (4r−4−k)! orders. These last identifications with uniform set densities are by hand.

## What this cannot prove on its own

Label players from 1 to 4r+1. In a shifted family a team can only be present if some prefix [t] contains more than t/4 of its players. Indeed if a team's j-th smallest player is at least 4j for every j, shifting it down generates all four disjoint residue classes of the first 4r players. This is the four-copy deadline test of [López](https://github.com/Javilop/erdos-1020-six-sets).

Assign each team passing the necessary membership condition weight 2/3 and every other team weight zero. This is a fractional vector. Moving a player to a smaller label cannot decrease its weight. It satisfies all the averaging inequalities above, including those for any relabelling of the five players. It also satisfies every unweighted inequality saying that among any three or four distinct teams at least one must be absent, expressed as sum of weights ≤ number of distinct teams minus one.

The number z of zero-weight teams can be counted by recording +1 for an unselected player and −3 for a selected one. The partial sums must stay nonnegative and the final sum is 1. Prefixing +1 gives words of length 4r+2 having strictly positive partial sums and total 2. Every such word begins with +1. Among the cyclic starts of any word with these increments and total 2, exactly two have strictly positive partial sums. To see this, use the last visits to the minimum prefix level and to one level above it before the final step. Both levels occur because upward steps are at most one. Starting immediately after either visit works. Any successful start must be at the last visit to its level and strictly below the minimum level plus two. Counting marked starts, including repetitions of periodic words, now gives

    z = 2 C(4r+2,r)/(4r+2) = 2 C(4r+1,r)/(3r+2).

Thus the weighted density is 2r/(3r+2), greater than 3/5 for r≥7. The construction meeting three players has density strictly below 3/5 when r>1, since 5(3r+1)(3r)(3r−1)−2(4r+1)(4r)(4r−1)=7r(r²−1)>0.

| r | Zero-weight teams | Total weight | Three-player construction |
|---|---|---|---|
| 8 | 1,068,012 | 8,544,096 | 8,031,231 |
| 9 | 8,579,560 | 77,216,040 | 71,952,364 |

For every triple the total exterior weight is at least 2(C(4r−2,r)−z)/3. In every core of size 4r−1 at least a third of the possible mass is missing. These bounds pass both numerical endpoint exclusions at ranks eight and nine. Run `lean Obstruction.lean` to check the table and threshold comparisons using a prefix dynamic program. Its entry k after n players counts the valid words with k selected players, by adding the two predecessor counts and retaining only 4k≤n. The recurrence interpretation and general cyclic counting proof are outside Lean.

## A specific constraint that detects this witness

Let A consist of player 2 and the final r−1 players. Let B consist of players 6 and 7 and the final r−2 players. At r≥8 both have weight 2/3. But if both were in a shifted family, shifting two copies of A to teams starting at 1 and 2 and two copies of B to teams starting at {3,4} and {5,6} would produce a matching. Fill the remaining slots with disjoint blocks from 7 through 4r. Each block is coordinatewise below its corresponding final segment. The valid inequality x(A)+x(B)≤1 therefore cuts this witness. The example does not settle whether all such two-team inequalities together suffice, and it is not a counterexample to the matching conjecture.

The integer comparisons in the Lean file use the improved exterior thresholds and the j=r thresholds of the [layer calculation](../middle/LAYERS.md). Run `python3 ../middle/witness.py` to test the weighted counts against the numerical filters at every prefix. These checks concern necessary counts only. They do not impose the underlying nonlinear operator hypotheses on the fractional vector.
