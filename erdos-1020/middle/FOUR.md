# Four consecutive blocks

## Restricted theorem

For 1≤r≤9 and n≥4r+1, every shifted family of r-sets with no four disjoint members, invariant under permutations within each of at most four consecutive blocks, has at most

    D(n,r) = C(n,r)−C(n−3,r)

members. The family meeting the first three players attains this size in the class. This is a computer-assisted argument. It does not impose any block symmetry on the unrestricted problem.

A second calculation measures the distance from this class at n=4r+1. Suppose a shifted family beats D. For **every** partition into four consecutive nonempty blocks, group teams by the counts in those blocks. The following numbers are necessary.

| r | Teams in occupied cells of density ≤3/4 | Minimum changes to reach any union of cells |
|---|---:|---:|
|8|600,001|200,001|
|9|5,000,001|1,666,667|

A change means inserting or deleting one team. The comparison union need not be shifted or matching-free. For three blocks, the [simultaneous calculation](#three-block-cross-check) gives larger lower bounds.

## Exhaustive certificate by branching

At n=4r+1 fix cuts a<b<c. Store every feasible profile by its cumulative counts at the three cuts. The weight is the product of the four binomial choices. More counts in earlier prefixes correspond to a coordinatewise larger profile. The eligible profiles of a shifted block-invariant family form an upward closed set.

Four profiles, with repeats allowed, are incompatible with membership together if their component sums fit under (a,b,c). To see this, assign distinct labels in order of increasing block deadline, filling the requests for all four teams. At every cut all requests due there fit. The last deadline is automatic since n≥4r. Every realized profile dominates its request. Conversely, profiles of any four disjoint teams obey these capacity constraints.

The verifier starts with all profiles except those whose four identical copies already fit. It maintains a set of available profiles and a subset fixed as included. The available total weight is an upper bound. If this bound is at most D, the branch is closed. Otherwise the verifier seeks four minimal available profiles fitting under the capacities. If any four fit, four minimal ones also fit by moving each downward. A heuristic moves chosen profiles upward while preserving the conflict. A separate capacity check verifies the resulting conflict.

Branch on the first of these four profiles to be absent. Its entire downward closure must be removed. All preceding profiles in the conflict and their upward closures are fixed as included in that branch. Repeated or previously fixed entries cannot be the first absent entry. All possibilities are covered because the conflict forbids including the entire row. If any branch cannot be closed the program reports a violation and exits with nonzero status. The unfiltered proof uses no spectral tests.

For n>4r+1 split by the largest label into deletion and link. Both are shifted and retain at most four blocks. If four disjoint members occurred in the link, at least four smaller unused players would be available to replace the last label separately in the four original teams, a contradiction. Thus both satisfy the hypotheses at (n−1,r) and (n−1,r−1). Pascal addition gives D(n,r). This double induction starts with rank one, which allows at most three players, and the computed cases n=4r+1. Fewer blocks can be refined to four at those sizes.

## Distance calculation

Let G be the union of profiles with density strictly above 3/4 in the shifted family F. As in the [three-block argument](README.md), G is shifted and has no four disjoint members by common permutations and the union bound. Put L=|F outside G|. Then

    L ≥ D+1−|G|,     L ≥ E_j−|G outside T_j| for every j,

where E_j are the [layer bounds](LAYERS.md), strengthened at j=1 by the [triple test](../triple/README.md). Each T_j uses the first 4j−1 labels. To count a profile outside T_j, split the one block containing the cut and sum the binomial weights for fewer than j marked players.

The filtered pass seeks L≤600,000 or L≤5,000,000 respectively. In addition to conflicts it closes branches where either lower bound already exceeds the proposed limit even with every available profile included. All branches close. For a cell of size w and density p≤3/4, the number of changes to fill or empty it is at least wp/3. Summing and rounding up proves the distance column.

## Three-block cross-check

The Python search in `envelope.py` uses the independent row enumeration in [the three-block note](README.md) with all j filters. With 56,415 and 132,709 leaves, it gives L≥722,710 and L≥6,405,400, hence distances of at least 240,904 and 2,135,134. The maximum sizes among the unions passing these necessary exterior-count tests are 6,978,537 and 62,536,395. The filters concern a hypothetical strict improvement. The restricted maximum without those filters remains D.

## Reproduction

Use GCC with libstdc++ for the bitset iteration extensions. Run from this directory.

```sh
g++ -std=c++17 -O3 four.cpp -o four
./four
python3 envelope.py
```

| r | Cut triples | Unfiltered search nodes | Filtered search nodes |
|---|---:|---:|---:|
|8|4,960|586,722|1,423,662|
|9|7,140|3,274,060|9,407,274|

The implementation uses 32-bit counts for disjoint cells whose total is bounded by C(37,9), and a 64-bit node counter. The compiled search has not been formalized. The [trace obstruction](../trace/README.md) illustrates why averaged inequalities alone leave a gap. AI-assisted work, independent review pending. Code under Apache-2.0 and notes under CC BY 4.0.
