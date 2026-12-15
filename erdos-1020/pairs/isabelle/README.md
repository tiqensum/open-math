# Sharp clique obstruction to all two-team cuts

Let n=4r+1. Use the prefix profile a(t) of a team A, counting members among the first t labels. In a shifted family with no four disjoint members, four profiles drawn with repetition must overload some prefix. Otherwise sort their 4r label occurrences and assign the i-th occurrence label i. The prefix condition ensures every reassignment moves weakly left. This realizes four disjoint teams in the family.

Call A alive if 4a(t)>t somewhere. Every other team is forced absent by four copies of itself. On the alive teams make a graph. Distinct A and B conflict if, for some k in {1,2,3}, every t satisfies

    k a(t) + (4−k) b(t) ≤ t.

This gives x(A)+x(B)≤1 in any shifted family under study. More generally each clique has at most one member. Its sum of membership indicators is at most one, and the inequality extends to mixtures of actual families.

## A sharp construction

For each j=1,…,r, take A_j consisting of the j consecutive labels from 3j to 4j−1 and the last r−j labels. The prefix profile is

    a_j(t) = max(min(j, max(0,t+1−3j)), min(r, max(0,t−3r−1))).

Each satisfies 4a_j(t)≤t+1, with equality exactly at t=4j−1. Thus each is alive. For distinct indices the two upper bounds cannot be tight together, so 2a_i(t)+2a_j(t)≤t by integrality. This is an r-clique using only 2+2 conflicts.

Conversely color each alive team by the first j with at least j players among the first 4j−1. Such j exists since an overloaded prefix containing j players has length at most 4j−1. Two teams of the same color overload the corresponding prefix for every choice of multiplicities. Hence the graph has both chromatic number and clique number exactly r.

## What the pair relaxation loses

Set every alive team's weight to 1/2 and every forced absence to zero. These weights are monotone under shifts, obey all pair cuts and satisfy every unweighted support inequality on three or four distinct teams. On the exhibited clique they total r/2, exceeding one for r≥3. This is the maximum possible mass over any clique of at least two vertices subject to all pair cuts. Indeed summing the pair inequalities of a clique of size m gives at most m/2, and m≤r.

The half-weight assignment demonstrates a local failure of integrality. Its total weight is below the three-player construction in the ranks under study. This example alone cannot decide the optimal total weight of the relaxation.

## Check

Run `isabelle build -D .` with Isabelle2026. The theory treats profiles as natural-number functions and assumes the prefix overload condition. It verifies the pair and finite clique inequalities, common-color exclusion, the spike arithmetic and conflicts, monotonicity and pair feasibility of half weights, and their violation of the clique bound. The passage to actual teams, counting colors and summing pair inequalities are written arguments.

AI-assisted note. Code under Apache-2.0 and text under CC BY 4.0. No priority claim.
