# A local bound for every rank from eight onward

AI-assisted working proof. Independent review pending. The finite checks here use exact Python arithmetic. No claim of priority, no global solution, and no assertion of complete formalization.

**Claim.** Let r ≥ 8 and n = 4r+1. Write k = r−1, N = 3k+1, M = C(N,k) and D = C(n,r)−C(n−3,r), with C denoting a binomial coefficient. Suppose a family of more than D teams of size r contains no four mutually disjoint teams. Then for **every** fixed triple of players the number e of teams avoiding that triple satisfies

    e > 2M − C(N−ceil(2r/3),k).

The conjecture would exclude such families entirely. The claim only excludes those sufficiently close to a triple cover.

## 1. Force a pair

Fix a triple. Let h count absent teams meeting it. We have e > h. For any exterior team (one avoiding the triple), randomly partition the N players outside both team and triple into three k-blocks plus one unused player. Attach one distinct triple member to each block. At least one resulting team must be absent. Uniform marginal probabilities imply h ≥ M.

Ranks 8 and 9 follow from the accompanying six two-pool certificates, which give at least the claimed thresholds. For ranks 10, 11 and 12 choose distances d = 8, 8 and 9 respectively. Thereafter take d = ceil(2r/3). We show that two exterior teams differ by at least d replacements.

For rank 10 use the Ahlswede–Khachatrian complete intersection theorem as in the rank-eight calculation. The maximum size of a 3-intersecting family is less than M (see verify.py). For all other ranks here, put v = 4r−2. If all exterior distances were below d, the polynomials

    P_E(x) = product over j = r−d+1,...,r−1 of (sum_{i in E} x_i − j)

would be independent on indicators of exterior teams by diagonal evaluation. Restricted to the r-slice, every such polynomial belongs to the span of squarefree monomials of degree d−1. Indeed collapse powers on Boolean inputs and sum over extensions of each lower degree monomial to degree d−1, obtaining a positive constant multiple on this slice. Thus e ≤ C(v,d−1). This is less than M by exact checks through rank 767. From rank 768 on, the binomial expansion at 1/5 gives

    C(v,d−1) ≤ (6/5)^(4r) 5^(2r/3) < 6.1^r,
    M ≥ C(3k,k) ≥ (27/4)^k / (3k+1) > 6.1^r.

The second estimate uses the modal probability in a Binomial(3k,1/3). The last strict inequality holds at 768 and grows in ratio thereafter.

We may reduce distance to exactly d. For two exterior teams E,G at greater distance, take x in E minus G and y in G minus E. Simultaneously replace y by x wherever applicable and the resulting team is absent. E survives, the replacement of G belongs, and e,h are unchanged. If a new matching arose it would use one new team. Undo that replacement if y is unused. Otherwise the unchanged team containing y had its x-version present originally, so exchange x and y between those two teams to recover an original matching. Repeat until the specified distance is reached.

## 2. The transfer construction

The two pools outside the triple and respectively E or G each have N points, d exclusive to that pool. Let x_i be the missing fraction for a uniform centre and a uniform k-block with i exclusive points, averaged over pools. Define L_i = C(d,i) C(N−d,k−i) and I = L_0. The i=0 teams coincide in both pools, whereas all other types are distinct, giving

    h ≥ 3I x_0 + sum_{i>0} 6 L_i x_i.

An ordered triple (a,b,c) of integers in [0,d] summing to d or d−1 gives x_a+x_b+x_c ≥ 1. Randomly deal disjoint blocks in one uniformly chosen pool with those exclusive counts and assign random centres. The required counts fit since one point is unused and d≤k. Count coefficients with multiplicity.

Start with row weights from twice M times the distribution of ordered block counts under an unrestricted uniform deal. Explicitly the weight of (a,b,c) is

    2M C(k,a) C(k,b) C(k,c) / C(N,d).

These weights supply 6 L_i copies of each variable. We must remove 3I copies of x_0 without changing other coefficients. The following sufficient conditions achieve this.

* Choose a symmetric collection of rows having exactly one zero, with total weight Z ≥ 3I. Remove the fraction 3I/Z of each. Let R_i be the coefficient of x_i removed for i>0, totalling 6I.
* Insert weight 2I of one balanced row summing to d, with entries floor(d/3) or ceil(d/3). Its coefficients B_i total 6I.
* Put F_i = sum over j=1,...,i of (B_j−R_j). If F_i ≥ 0 and at most the weight A_i of original ordered rows (i,b,c) with positive entries and sum d−1, move weight F_i from such rows to (i+1,b,c). Different i use disjoint source rows untouched by the removal. These transfers cancel all positive-type changes by telescoping. F_d = 0.

The resulting weights are nonnegative, give exactly the required coefficients, and sum to 2M−I. Thus h ≥ 2M−I. Since d ≥ ceil(2r/3), this proves the asserted bound.

For ranks 10–767 run `python3 verify.py`. The selected nonzero entries of removal rows are both at least floor(d/3), or at least 3 for rank 11. The code scales weights by C(N,d)/M and clears the denominator Z. Vandermonde gives the availability formula

    A_i = 2M C(k,i) [C(2k,d−1−i)−2 C(k,d−1−i)] / C(N,d)

for positive i with d−1−i positive. Outside the tested range the flow is zero.

## 3. Analytic verification for r ≥ 768

Here d ≥ 512. Select exactly-one-zero rows with both other entries between 7d/16 and 9d/16. Given first count zero and the unused point's exclusive status u in {0,1}, the remaining counts split d−u marked points over two equal blocks. The first of these counts has mean (d−u)/2 and variance at most d/4 by hypergeometric sampling. By Chebyshev the probability either count is outside the interval is at most

    (d/4)/(d/16−1/2)^2 < 1/2.

The two deviations from their common mean have equal magnitude. Summing over the three zero positions gives Z ≥ 3I. The balanced entries are smaller than all selected positive counts, so 0 ≤ F_i ≤ 6I, and only floor(d/3) ≤ i ≤ 9d/16 can require transfers.

For this range, t = d−1−i ≥ 2. We have C(k,t)/C(2k,t) ≤ 2^(−t), so

    A_i / I ≥ C(k,i) C(2k,d−1−i) / C(2k+1,d)
            = [d/(2k+1)] C(d−1,i) product_{j=0}^{i−1} (k−j)/(2k−d+2+j).

The prefactor is at least 1/3. Every product factor is ≥ 1/4 by k ≥ d and j ≤ 9d/16. For the first floor(d/4) factors it is ≥ 1/2 since 3j ≤ d−2. Also C(d−1,i) ≥ C(d,i)/3. With binary entropy H, the modal probability of Binomial(d,i/d) gives C(d,i) ≥ 2^(d H(i/d))/(d+1). Here 0.33 ≤ i/d ≤ 9/16, so H(i/d) ≥ H(0.33) > 0.91 by symmetry and concavity. Consequently

    A_i / I ≥ 2^(0.035d−1) / [9(d+1)] > 6.

The final bound increases from d=512. This supplies all transfers.

## Scope and references

The starting point is the [Erdős matching problem](https://www.erdosproblems.com/1020) and [Javi López's treatment of six and seven](https://github.com/Javilop/erdos-1020-six-sets). For the complete intersection theorem see [Filmus](https://arxiv.org/abs/1610.00756). The polynomial dimension argument is the standard Ray-Chaudhuri–Wilson method. The note concerns the ordinary matching problem with four forbidden teams, at the single ground-set size 4r+1 for each rank. It gives no upper bound on e for families far from every triple cover.
