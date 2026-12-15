# The same local exclusion for all larger player counts

Fix any triple of players. Suppose a family with no four pairwise disjoint teams has more teams than the list of all teams meeting this triple. For r=8 and every n≥33, at least 467,182 teams must miss the triple. For r=9 and every n≥37, at least 3,281,901 must miss it. The triple is arbitrary.

The starting sizes follow from [five exteriors](four/FIFTH.md). Here is a direct extension which does not require a solution at rank seven or an unrestricted theorem at rank eight.

Let N=n−3−r, M=binom(N,r−1). As in the main proof, e>h≥M. At n=36 for rank eight, M=480,700. At n=41 for rank nine, M=4,292,145. These suffice thereafter by monotonicity.

For the remaining five sizes the maximum size A of a 3-intersecting family on n−3 players is smaller than M by the [complete intersection theorem](https://arxiv.org/abs/1610.00756). So choose two exteriors differing by at least r−2 replacements. Each forces at least M one-centre holes, and at most 3 binom(N−(r−2),r−1) can be counted by both. Write P for the resulting lower bound on their union.

| r | n | M | A | P | Extra needed from third pool to reach the stated threshold for h | Extra certified and used |
|---|---|---|---|---|---|---|
|8|34|245,157|98,280|431,970|35,211|75,936|
|8|35|346,104|118,755|596,736|0|0|
|9|38|1,562,275|906,192|2,897,804|384,096|476,748|
|9|39|2,220,075|1,107,568|4,062,240|0|0|
|9|40|3,108,105|1,344,904|5,605,740|0|0|

At 34 and 38, the number of possible exteriors within three replacements of either chosen team is at most twice the sum of binom(r,i) binom(N,i) for i=0 through 3. This is respectively 212,890 and 460,670, less than M. Choose a third exterior beyond both neighborhoods. In its pool mark four players from each earlier team. Restrict the pool to **any 3r−2 players including both marks**, which together use at most eight players. The [two-mark certificate](four/README.md) applies unchanged inside this smaller pool. Each resulting hole hits both earlier teams, so none was counted in P. Thus e>h gives the stated conclusion.

Run `lean Tail.lean` for the five finite inequalities and the two cutoff comparisons. These arithmetic checks assume the combinatorial bounds above. The two-mark weights are separately verified by `python3 four/check.py`. AI-assisted research draft. Text under CC BY 4.0 and code under Apache-2.0.

## Lifting the general two-pool bound

For every r≥8, the [general two-pool exclusion](general/README.md) at n₀=4r+1 also holds, with the **same fixed threshold**, at every n≥n₀. Put M₀=binom(3r−2,r−1). In fact any bound e>B at n₀ with B≤2M₀ propagates.

Suppose a counterexample of size above the triple construction has e≤B. Label the designated triple first and shift the family fully to the left. Each elementary replacement preserves size and the matching constraint by the exchange argument in the general note. It cannot increase e. Proceed by induction on n>n₀. Delete the largest label, writing the family as its deletion and link. If the deletion beats the rank-r construction at n−1, the inductive bound already contradicts e≤B. Otherwise the link beats the rank-(r−1) construction at n−1 by Pascal addition.

The link has no four disjoint members. If it had four, their union would occupy 4(r−1) players and there would be at least four unused smaller labels, since n−1≥4r. In the original shifted family replace the largest label by distinct unused labels to obtain a matching.

The largest label has minimum degree among noncentres in the exterior family by shiftedness. Thus the number of link exteriors is at most re/(n−3), by summing degrees. Yet the one-pool bound applied to this link requires strictly more than binom(n−r−3,r−2) exterior teams. These are incompatible since

    re/(n−3) ≤ 2r M₀/(4r−1) ≤ binom(3r−1,r−2) ≤ binom(n−r−3,r−2).

The middle inequality reduces to 4r³−23r²+8r−1 ≥ 0, valid for r≥8. This proves the lifting statement. The argument is on paper. The stronger thresholds from five exteriors exceed its stated limit and use the direct checks above.
