# The middle under three-block symmetry

Research draft, AI-assisted. This note studies n=4r+1 with four forbidden disjoint teams. It gives an exact restricted maximum and a quantitative requirement for arbitrary shifted counterexamples. The unrestricted maximum remains unresolved here.

A shifted family remains closed under replacing a player by any smaller unused label. Partition [n] into any three consecutive nonempty blocks by cuts a<b. For each team its profile (x,y) records the number of players in [a] and [b], respectively. A block-invariant family is a union of entire profiles.

## Results

Write D=C(n,r)−C(n−3,r), K=C(n−2,r). For a family F, write e(F) for the number of teams missing [3], and g(F) for the number inside [n−2]. The two necessary conditions used below are e(F)≥E and K−g(F)≥H.

|r|D|E|H|Maximum with both filters under shifted three-block symmetry|
|---|---|---|---|---|
|8|8,031,231|467,182|909,633|7,717,281|
|9|71,952,364|3,281,901|8,072,870|69,125,995|

These maxima range over all cuts. The maximum without filters equals D. Requiring at least two players among the first seven attains both filtered maxima. Four disjoint teams would require eight such players. This example also shows why the two endpoint filters alone leave room for large families. The maximizing example satisfies the filters even with any triple and any core, by shiftedness.

More generally, if a shifted family F beats D and satisfies both filters, then **for every cut pair** the following lower bounds hold.

|r|Teams of F in profiles of density at most 3/4|Symmetric difference from any union of profiles|
|---|---|---|
|8|313,951|104,651|
|9|2,826,370|942,124|

In particular this excludes any counterexample which, after ordinary shifting, is sufficiently close to a family defined by two prefix counts.

## Why the search is exhaustive

For shifted block-invariant families, profile membership is increasing in both counts on the feasible domain. Increasing either count moves players left. More precisely, to reach any dominating feasible pair, keep the common counts in each block, then fill the deficits using surplus from later blocks. For a given x the feasible y are all integers from max(x,r+b−n) to min(r,x+b−a). Hence the row is empty or specified by its least occupied y. If the previous row has minimum t, the next minimum is at most max(t,x), since this is a feasible dominating value. An empty previous row imposes no restriction.

Four occupied profiles, allowing repetition, give a matching after shifting exactly when their x-sum is at most a and y-sum at most b. Necessity for an actual matching follows from capacity. For sufficiency give the four teams their requested places by filling all first-block requests first, then second-block requests, then the rest, using consecutive distinct labels. All deadlines are met, so each realized profile dominates its requested one. For each choice of four rows only their least y values need testing. These tests give a full enumeration of shifted matching-free block-invariant families.

The script weights a profile by C(a,x) C(b−a,y−x) C(n−b,r−y). Restricting each block to [4,n] or [1,n−2] gives the exterior and core weights. It checks 56,415 leaves over 496 cuts at rank eight and 132,709 over 630 cuts at rank nine, counting a family again when represented by other cuts.

## From arbitrary shifted families to a numerical gap

For any shifted matching-free F let G be the union of all profiles with F-density strictly greater than 3/4. Density is increasing under profile domination. Indeed, couple a team of each profile by a leftward replacement as above, then apply common uniform random permutations within the three blocks. A replacement always travels to a strictly earlier block, and the resulting marginals are uniform. Thus G is shifted.

If G contained four disjoint teams, apply common uniform permutations within blocks to them. Each resulting team fails membership in F with probability strictly below 1/4. By the union bound all four can belong to F simultaneously, a contradiction. So G is among the enumerated families. Neither independence nor exact three-block symmetry of F is assumed.

Let L count teams of F outside G. If F beats D and passes the endpoint filters, then

    L ≥ max(D+1−|G|+max(0,H−K+g(G)), E−e(G)).

Indeed at least max(0,H−K+g(G)) teams of G are absent from F inside the core. Also at most L additional exterior teams are possible. Minimizing the right side over all enumerated G gives the first column of lower bounds. For any union of profiles, the number of changes needed on a cell of size w and density p is at least w min(p,1−p). When p≤3/4 this is at least wp/3. Sum and round up for the distance column.

Run `python3 profiles.py` under Python 3.10 or later with assertions enabled. The endpoint inputs come from the five-exterior and complete-family notes. The filtered search and the distance implication are conditional on those inputs. The unfiltered search stands independently. The counting argument and enumeration have not been formalized in a proof assistant. Code under Apache-2.0, text under CC BY 4.0.
