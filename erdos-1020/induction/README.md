# Four teams • conditional propagation

Run `lean Induction.lean` under Lean 4.19.0 with Std only.

The source formalizes the shifted deletion/link argument in [Javi López's paper, sections 4 and 25](https://github.com/Javilop/erdos-1020-six-sets). It uses decreasing lists of distinct labels from 0 to n−1. The condition Blocked says that for any four edges, allowing repetitions, some prefix of length t contains more than t occurrences counted across those four lists. Such an overload prevents packing the four lists into disjoint teams by moving their labels downward.

At the last vertex, split a family into edges avoiding it and edges containing it with the vertex removed. Both lists retain the prefix obstruction. In the link, any overload witnessed before removal must occur at a prefix omitting the removed label, because the whole ground set has room for all four teams. The family sizes add, and so do the two cover targets by Pascal's identity.

Theorem ranks89 takes three hypotheses for blocked families. The upper bound of binom(n,r)−binom(n−3,r) is assumed at rank seven for n≥29, rank eight for n=33 and rank nine for n=37. From them Lean proves the bound for ranks eight and nine for every n≥33 and n≥37 respectively. Theorem allRanks propagates from any starting rank given one base at each higher rank.

These results are conditional. They do not prove the diagonal cases or formalize the separate compression argument taking arbitrary four-matching-free families to blocked ones. No uniqueness claim is made.
