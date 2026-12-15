# Four exterior teams force additional missing teams

Tiqen Open Math • Research draft • AI-assisted • 15 December 2026

This builds on the two-pool argument for Erdős 1020. Use its notation. For any fixed triple of centres, h counts missing teams meeting that triple, e counts teams avoiding it, and a strict improvement requires e>h. The new necessary lower bounds on e are **449,398** on 33 players for rank 8, and **3,164,778** on 37 players for rank 9. They apply simultaneously to every choice of centres. We do not claim the global maximum.

## Counting without overlap

Write E₁,E₂,… for teams avoiding the centres. Pool i consists of the 3r−2 players outside both the centres and Eᵢ. A hole charged to pool i is a missing team with one centre and r−1 players in that pool. Start with the pair bound on distinct holes in pools 1 and 2. For each subsequent pool i choose a marked subset of each earlier team Eⱼ lying in pool i. The available size is the distance |Eⱼ minus Eᵢ|. Count holes only when their block of r−1 players hits **every** one of those marked subsets. This makes them ineligible in every earlier pool.

For three marks A,B,C, partition the pool into eight cells in this order: ABC, AB only, AC only, BC only, A only, B only, C only, unmarked. For two marks duplicate B as C. Let the cell sizes be m. A block profile p specifies its counts in these cells, totals r−1 and hits every mark. There are

    N(p) = 3 times the product over cells i of binom(mᵢ,pᵢ)

possible teams of that profile. Write x(p) for the fraction missing. If three profiles together fit coordinatewise within m, assign centres by uniform permutation and deal the three blocks by uniform permutations within each cell. Each team is marginally uniform in its profile. Together with Eᵢ they would form four disjoint teams, so the three missing fractions sum to at least one, with repetitions counted.

For each feasible cell pattern, four.json supplies a nonnegative rational weight on certain triples of profiles. The total weight using each profile with multiplicity is at most N(p). Thus the weighted inequalities force at least the ceiling of the sum of weights in new holes. The checker enumerates all feasible cell patterns independently and checks all weights exactly.

| Rank | Mark sizes | Patterns | Guaranteed new holes |
|---|---|---:|---:|
|8|4,4|5|75,936|
|8|4,4,4|81|38,808|
|9|4,4|5|476,748|
|9|5,5|6|722,609|
|9|4,4,5|94|322,776|

## Choosing the teams

Write B(r,d) for the number of r-sets at distance strictly below d from a given r-set among the 4r−2 noncentres. It is the sum, from j=0 to d−1, of binom(r,j) binom(3r−2,j). Use the [Ahlswede–Khachatrian complete intersection theorem](https://arxiv.org/abs/1610.00756) for the pair selections cited below.

**Rank 8.** Start with the previous pair at distance at least 6, forcing h≥329,648. Since B(8,4)=92,885, there is a third team at distance at least 4 from both. This gives h≥405,584. A 2-intersecting family on 30 noncentres has size at most 376,740. We can now select a fresh pair at distance at least 7, forcing 334,653 holes by the pair certificate. Greedily add teams 3 and 4 at distance at least 4 from all predecessors, since even three balls of size 92,885 cover fewer than e. Thus h≥334,653+75,936+38,808=449,397.

**Rank 9.** Start with h≥2,119,392. A 3-intersecting family on 34 noncentres has size at most 736,281. Pick E₃ first. Even after removing its ball of size B(9,4)=204,226 there are more than 736,281 exterior teams available, so choose E₁,E₂ at distance at least 7 among them. The pair and E₃ force h≥2,119,392+476,748=2,596,140. Repeat with B(9,5)=1,798,126. Again there are more than 736,281 candidates left. This gives h≥2,119,392+722,609=2,842,001.

Finally choose E₃ and E₄ at distance at least 5, possible since e>B(9,5). Exclude the radius-below-5 ball of E₃ and the radius-below-4 ball of E₄. At most 2,002,352 candidates were excluded. Again more than 736,281 remain, so select E₁,E₂ at distance at least 7. Charge the pair first, then E₃ with marks of sizes 5,5 and E₄ with marks of sizes 4,4,5. This gives h≥2,119,392+722,609+322,776=3,164,777.

Each fresh selection replaces the preceding bound. No holes are added across different selections. The final step uses integrality and e>h.

## Verification

Run `python3 check.py` with Python 3.10 or newer. No package installation required. Each JSON record contains rank, mark parameter, mark count, the first seven cell sizes and weighted rows. Each row contains three zero-based profile indices in lexicographic order, a numerator and a denominator. To regenerate a feasible certificate optionally use `python3 generate.py` with NumPy, SciPy and tri.py, then repeat the exact check. Different solvers may choose different weights.

The checker takes the pair certificate bounds as inputs. Run the two-pool checker separately. This extension checks rational arithmetic in Python. The selection and averaging proofs above have not been formalized. Code licensed under Apache-2.0, text and certificate under CC BY 4.0.
