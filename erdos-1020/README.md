# Four disjoint teams • a local bound at ranks 8 and 9

Research note, 15 December 2026 • Tiqen Open Mathematics • AI-assisted derivation and code • review pending

Choose three players. Listing every team that includes one of them prevents four teams from being disjoint. How many teams would we have to add outside this list to have any chance of beating it? We give a lower bound. The global maximum remains unproved here.

## Current results and scope

The [support inequalities](pairs/README.md) show that all two-team tests together fail at every rank from eight onward. Three-team tests eliminate the exhibited witnesses and give a bound allowing nonuniform exterior weights at ranks eight and nine.

The [four-block search](middle/FOUR.md) proves the cover bound for shifted families whose membership depends only on counts in up to four consecutive blocks, for ranks 1 through 9 and n≥4r+1. The unrestricted problem remains unresolved in this work.

At 33 or 37 players, a shifted counterexample would have to differ from **every** four-block union by at least 200,001 or 1,666,667 teams respectively. This uses [adjacent layers](middle/LAYERS.md) and [three-block rounding](middle/README.md). The [fractional obstruction](trace/README.md) shows why averaged constraints alone fall short.

| Rank | Any triple must be avoided by at least | Any group of 4r−1 must lack at least |
|---|---:|---:|
|8|841,356 teams|1,266,621 teams|
|9|7,420,240 teams|11,260,960 teams|

These two columns apply at all n≥4r+1 to a hypothetical strict improvement, with no symmetry assumption. At every rank r≥8 the [mixed operator test](triple/README.md) gives more than C(4r−2,r)/8 outside each triple, and the [variance test](variance/README.md) gives more than 15% missing in every group of 4r−1. At the two starting sizes the layer calculation further strengthens the missing counts to 1,361,626 and 12,171,930.

For the latest work run `python3 triple/check.py`, `python3 variance/check.py`, `isabelle build -D variance`, `lean trace/Trace.lean`, `lean trace/Obstruction.lean`, `lean middle/Layers.lean` and `python3 middle/audit.py`. The four-block note includes the search commands. The formal proofs cover selected steps. The spectral calculations and combinatorial reductions require independent review.

## Earlier bounds and proofs

The [complete-family exclusion](core/README.md) gives a complementary bound. At every rank r ≥ 8 and n ≥ 4r+1, a strict improvement would have to omit more than 10.8% of the teams in every group of 4r−1 players. For rank eight at least 909,633 teams must be missing from every group of 31. For rank nine at least 8,072,870 must be missing from every group of 35. These are working results with partial formal checks.

### Distance from the three-player construction

If a family beats the size of the list of all teams meeting a designated triple, then **for every triple** at least the following number of its teams must avoid all three players.

| Team size | Number of players | Teams avoiding the triple |
|---|---|---|
| 8 | Any n ≥ 33 | ≥ 467,182 |
| 9 | Any n ≥ 37 | ≥ 3,281,901 |

The key counting step is to mark players from earlier teams. A missing team that touches every mark cannot have been counted in any earlier pool. This lets us add successive lower bounds without counting the same team twice.

1. The two-team calculation below uses the complete intersection theorem and six systems of weighted inequalities.
2. [Four exterior teams](four/README.md) and [a fifth team](four/FIFTH.md) strengthen the bounds at 33 and 37.
3. [Larger player counts](TAIL.md) extends these exclusions directly. It also shows how smaller bounds propagate in every rank from eight onward.
4. [Two pools in arbitrary rank](general/README.md) treats r≥8. [Greedy packing](packing/README.md) handles arbitrary matching limits and gives a stronger asymptotic estimate.
5. [Deletion and link](induction/README.md) explains the conditional route to the full upper bound. An unconditional proof at each new starting size is still missing.

These are research drafts. They rule out a class of counterexamples. They do not establish that the displayed construction is optimal. Independent checks and better certificates are welcome.

### Reproduce from this directory

| Command | Scope |
|---|---|
| `python3 check.py` and `lean Bounds.lean` | Two-team certificate arithmetic |
| `isabelle build -D isabelle` | Finite averaging and six conditional linear implications in Isabelle2026 |
| `python3 four/check.py` and `python3 four/fifth.py` | Rational and integer checks for additional teams |
| `lean Tail.lean` | Five intermediate sizes and two cutoff comparisons |
| `python3 general/verify.py` | Transfer inequalities for ranks 10 through 767 |
| `python3 packing/packing.py` and `lean packing/Packing.lean` | Packing examples and conditional arithmetic induction |
| `lean induction/Induction.lean` | Propagation for families satisfying the prefix condition |

Use Python 3.10+ with assertions enabled, Lean 4.19.0 and Isabelle2026. Only optional certificate generation needs SciPy and NumPy. The counting arguments, the analytic tail and the bridge from arbitrary families to formal premises require human review. Text and certificate data are under CC BY 4.0 and code is under Apache-2.0 throughout this folder.

## Starting calculation at 4r+1 players

The following first bounds use two exterior teams. See the stronger results above.

| Team size r | Players n | List size D | Minimum outside teams in a strict improvement, for every triple |
|---|---|---|---|
|8|33|8,031,231|329,649|
|9|37|71,952,364|2,119,393|

## Proof of the initial two-team bound

Let F be a family of r-sets with no four disjoint members. Fix any triple C. Put v=n−3 and D=binom(n,r)−binom(v,r). Let e count members avoiding C and h count missing teams meeting C. Then |F|=D+e−h. Assume |F|>D, so e>h.

For each exterior member E, count missing teams consisting of one centre in C and r−1 players outside C and E. There are at least M=binom(v−r,r−1) such holes. Indeed, randomly assign disjoint ordered blocks of r−1 players from outside C and E to the three centres by a uniform permutation. There is room since n≥4r. One of these three teams must be missing, since E would complete a matching. Each centre sees a uniform block, so the expected number missing is the count divided by M. Thus e>M.

If all exterior pairs shared at least three players, the Ahlswede–Khachatrian complete intersection theorem would bound e by the largest family requiring at least 3+i points from a fixed set of 3+2i points, over 0≤i≤r−3. The maxima are 80,730 and 736,281 respectively. These are below M = 170,544 and 1,081,575. Hence two exteriors E and G have distance d = |E minus G| in {r−2,r−1,r}.

## Counting the holes forced by this pair

The two pools of players outside C and respectively E or G each have 3r−2 players. Their shared part has m=3r−2−d players. Each pool has d exclusive players.

For i=0,...,r−1 let x_i be the fraction missing among teams formed from one centre and a block of r−1 players in a pool, of whom i are exclusive. Average uniformly over centres, pools and blocks of that type. For i=0 both pools give the same list. For i>0 their lists are disjoint. Types with zero count may be assigned zero. Thus

    h ≥ Σ_i 3 (2 if i>0 else 1) binom(d,i) binom(m,r−1−i) x_i.

Each row ((a,b,c),w) of rows.txt gives x_a+x_b+x_c ≥ 1. Indeed, a+b+c is d or d−1, so three disjoint blocks of these types fit in one pool, leaving one unused player. Choose a uniform pool, a uniform ordering of centres and uniform permutations within its shared and exclusive parts. Deal those counts into the blocks. Each marginal is uniform as required, and all three teams together with the excluded exterior would be forbidden. Multiply by w and sum. The resulting coefficients match the displayed sum exactly. This proves the following bounds.

|r|d|h at least|
|---|---|---|
|8|6|329,648|
|8|7|334,653|
|8|8|337,656|
|9|7|2,119,392|
|9|8|2,138,840|
|9|9|2,150,280|

Since e>h, the claimed limits follow. The argument works for every choice of C without shifting. The pair bounds are sharp for the subproblem of blocking these two exteriors alone. Delete every one-centre team at one fixed centre whose block lies in either pool. This costs exactly twice M minus the shared block count. Additional matching constraints could force further deletions.

## Reproduction and remaining question

Run `python3 check.py` and `lean Bounds.lean` with Lean 4.19.0. Integer row weights came from linear programming, then exact verification. Each line records r, d, H, and the weighted triples. Lean checks the arithmetic including row validity and coefficient identities. The averaging proof and the complete intersection theorem are mathematical inputs outside that formalization. No novelty or global solution is claimed.

To finish these two sizes one must still exclude a family with many exteriors for every triple. For all larger sizes, the shifted deletion and link induction in [López, sections 4 and 25](https://github.com/Javilop/erdos-1020-six-sets/blob/main/paper.tex) would propagate successful base bounds using his rank-seven result as input. At n=4r average over partitions, and below 4r every family qualifies.

See [Erdős 1020](https://www.erdosproblems.com/1020), [López’s project](https://github.com/Javilop/erdos-1020-six-sets) and [Filmus on the complete intersection theorem](https://arxiv.org/abs/1610.00756). Original code under Apache-2.0. Note and certificate under CC BY 4.0.
