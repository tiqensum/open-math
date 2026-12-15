# A common test for every threshold family

AI-assisted working note. Four disjoint teams are forbidden, n=4r+1, and D=C(n,r)−C(n−3,r). Fix j from 1 to r and mark any m=4j−1 players. The family T consisting of teams with at least j marked players cannot contain four disjoint teams. The choices j=1 and j=r are the usual cover and complete constructions. This argument treats the intervening choices as well.

## Necessary counts for a strict improvement

If |F|≥D+1, at least the following numbers of teams in F must have fewer than j marked players, for every choice of marks. The entries here use μ=1/9. For j=1 the [single-triple calculation](../triple/README.md) gives stronger values used in the searches.

| j | r=8 | r=9 |
|---|---:|---:|
|1|743,791|6,648,811|
|2|963,690|8,574,837|
|3|1,043,935|9,260,102|
|4|1,096,651|9,695,794|
|5|1,141,412|10,050,489|
|6|1,186,713|10,387,770|
|7|1,246,408|10,753,328|
|8|1,504,133|11,259,985|
|9| |13,516,835|

## Proof

Put v=n−m, d=r−j, w_i=C(m,i) C(v,r−i), A=sum of w_i below j, B=w_j, and g=D+1−|T|. Shift unmarked players into marked positions whenever the replacement is absent. This preserves the matching condition by the [exchange argument](../triple/README.md), and the number of teams outside T cannot increase. In the resulting family, densities increase across successive feasible marked counts. Indeed, replace a random unmarked player by a uniformly chosen unused marked player. Uniform input on one layer yields uniform output on the next and membership persists.

Let X indicate membership at marked count j−1 and Y indicate absence at count j. Put p=E[X], q=E[Y], h=Bq. Then

    A p ≥ |F outside T| ≥ g + h.

The second inequality includes only the missing teams at exactly j. The bound on h applies after shifting. The resulting lower bound on the number outside T transfers to the original family.

Pair the two layers in two ways. First, choose a uniform lower team and a uniform disjoint upper team. If the first belongs, deal three disjoint upper teams outside it by independent permutations of the two remaining groups. There are exactly 3j marked players and 3d+1 unmarked players available. One upper team must be absent, giving E[XY]≥p/3. Second, pair by the single replacement above. Here E[XY]=0.

## Spectrum of the combined operator

In each group the two subset sizes are s and s+1, with (N,s) equal to (m,j−1) or (v,d). In the second group the direction is reversed. Let D₀ and J denote the two conditional averaging operators for disjointness and containment. On degree a from 0 through s put

    b_a = (s)_a (N−s−1)_a / [(s+1)_a (N−s)_a],
    t_a = (−1)^a (s+1)_a / (N−s−1)_a,

using falling factorials. The squared singular value for J is b_a, and disjoint averaging is t_a times containment averaging on that degree. Here the degree-a subspace is the span of a-point containment indicators orthogonal to lower degrees. The [single-triple proof](../triple/README.md) computes the top coefficients. Subtracting t_a J cancels the top coefficient, and the result is orthogonal to lower degrees because both adjoints preserve the filtration. Hence the difference vanishes. Taking adjoints preserves the ratio. Degrees above the smaller size contribute zero.

The joint operators are tensor products across the two groups. For the sum of disjoint averaging and μ times replacement averaging the squared norm off constants is

    L = max b_a b'_c (μ+t_a t'_c)^2,

excluding (0,0). Primes refer to the unmarked group. Only (1,0),(0,1),(2,0),(0,2),(1,1) need testing when feasible. For total degree at least two, choose a coordinatewise smaller or equal pair summing to two. Both b and absolute t are nonincreasing and the product of signs becomes positive. This proves the reduction also when one group has only degree zero.

Centring and Cauchy–Schwarz give, for z=1/3−(1+μ)q positive,

    p z² ≤ L (1−p) q (1−q).

Set P=(g+h)/A. Since p≥P, the same inequality must hold with P. With g>0 and P<1, divide by (1−P)q(1−q) for q>0. The left side factors into P/q, z/(1−P), z/(1−q). Each is positive and nonincreasing up to the tested endpoint, using 3(1+μ)(A−g)>B for the second. At q=0 the inequality already fails. Thus a strict violation at h=H excludes every smaller h as well. Each table entry equals g+H+1.

Run `python3 layers.py` to print the first h left by the test and its corresponding exterior count. It enumerates all degree pairs using exact fractions. Run `lean Layers.lean` for the same 17 excluded endpoints using at most five degree pairs and integer cross products. The spectral proof, shift and monotonicity argument are outside Lean. No assertion of global optimality or priority is made.
