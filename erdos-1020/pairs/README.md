# Two distinct teams do not suffice

For n=4r+1 and every r≥8, there is a **zero-one** shifted assignment exceeding D=C(n,r)−C(n−3,r) which satisfies every matching cut supported on at most two distinct teams. It fails a specific three-team cut. Thus even integrality together with all the pair cuts cannot prove the target. These are relaxation witnesses, not matching-free families.

Use 1-based labels and write a(t) for a team's number of labels in [t]. A list passes the deadline test when the sum of its counts is ≤t at every prefix. In a shifted family all four listed teams cannot simultaneously belong if the list passes, since sorting the occurrences and assigning successive labels creates four disjoint teams by leftward shifts.

## Construction

Start with all teams meeting [3]. Add all E=C(4r−6,r) teams contained in [4,4r−3]. Denote the rightmost added team by R=[3r−2,4r−3]. Delete every original team A for which some m in {1,2,3} satisfies

    m R(t) + (4−m) A(t) ≤ t   for every t.

Any two original teams overload [3] for every multiplicity split. Any two added teams overload [4r−3]. For a mixed pair the added team has at least as many players in each prefix as R, so feasibility would have forced the original team's deletion. Single-support lists also overload one of these prefixes. The assignment is shifted since moving an original team left preserves a failed test, and any shift of an added team into the original class still overloads [4r−3] together with R.

## Exact counts

| r | D | Added | Deleted | Excess |
|---|---:|---:|---:|---:|
| 8 | 8,031,231 | 1,562,275 | 1,049,841 | 512,434 |
| 9 | 71,952,364 | 14,307,150 | 9,510,202 | 4,796,948 |

The dynamic program in `pair.py` scans the indicator word of A, tracking the number of selected labels, whether [3] was hit, and the multiplicities whose deadline tests have survived. For each word position it branches on membership of that label, giving exact counts by induction.

For a uniform proof bound deletions from above using only the first three and last four labels. If m works, every first t≤3 has at most t/(4−m) selected labels, and every last t≤4 has at least (t−1)/(4−m) selected labels. The latter follows from the deadline at n−t since R avoids all four last labels. Over these seven bits, requiring a hit on [3], the number of patterns passing for some m by total weight j=0,...,7 is

    c = (0,0,2,10,12,15,7,1).

Thus deletions are at most U=sum c_j C(4r−6,r−j). Multiply (E−U)/E by the positive product of 3r−5+i for i from 0 to 6. Since C(4r−6,r−j)/E is the falling factorial (r)_j divided by the rising factorial of length j starting at 3r−5, this gives a degree-at-most-seven polynomial. Its coefficients in ascending powers of r−8 are

    346308480, 353840592, 153409500, 36627668, 5205918, 440786, 20598, 410.

All are positive. The Python checker verifies the identity at eight distinct ranks with exact integer arithmetic.

## A three-team cut

Take A consisting of 1, the last r−3 members of R, and n−1,n. Take B consisting of 2, the last r−2 members of R, and n. Both survive. For A the first label requires m≥3, but the last four labels require 4−m≥2. For B the first two labels require m≥2, but the last four require 4−m≥3. The list R,R,A,B passes every deadline. Up to just before R only the two initial labels contribute, within R the total prefix count grows by at least two per step and ends exactly at the deadline, and the final four labels have occupancies 0,0,1,2. Therefore x(R)+x(A)+x(B)≤2 is a valid cut violated here.

AI-assisted research note, independent review pending. Code under Apache-2.0 and text under CC BY 4.0.

## What survives and what fails

The same construction passes every valid inequality of the stable set polytope of the pair conflict graph, since it is itself a stable set. Mixing it in any positive proportion below one with the three-player construction gives genuinely fractional examples above D. For the zero-one witness, `python3 filters.py` also checks the earlier outside and exact-layer numerical tests at all 17 distinguished prefixes across both ranks. This does not check nonlinear assumptions behind those tests. The [second construction](second/README.md) gives an alternative explicit fractional example.

The [general support theorem](DEADLINE.md) handles any number of distinct teams. There is a different limitation even if all support inequalities are used. The [half-weight vector](isabelle/README.md) passes them all, since s/2≤s−1 for s≥2 and the forced absences are zero. Yet it violates an r-clique inequality. Its objective is below D. This separates the relaxation from the convex hull without deciding the maximum.

## Charging the interior deficits

Write h for the sum of 1−x over all teams meeting [3], e for the weight outside. The target is equivalent to h≥e. Assume box bounds and the support cuts on at most three distinct teams. No symmetry of the interior is required.

For any r≥8 put z=4r−6 and partition the labels into the first three, the middle z and the last four. A cell with i initial and k final players has size

    W(i,k) = C(3,i) C(4,k) C(z,r−i−k).

For i=1,2 and k=2,3,4 draw A uniformly in this cell and B uniformly in cell (1,max(0,3−k)), coupled disjointly by dealing from uniform permutations in each region. The list R,R,A,B passes. Before R there is no overlap. Within R the excess over the deadline increases, but at the right endpoint at least three occurrences are still to come. After R the excess cannot increase. Thus the two mean deficits sum to at least x(R).

Multiply each inequality by W(i,k). Set a=W(1,2)+W(2,2) and b equal to the sum over i=1,2 and k=3,4. The partner cells are used within capacity, since W(1,1)≥a and W(1,0)≥b. Hence

    h ≥ (a+b) x(R),     a+b > E.

For the three comparisons, divide the differences by E and multiply by the product of 3r−5+j over j=0,...,5. Binomial ratios as above give degree at most six. The three positive coefficient lists in `charge.py` are verified at seven ranks. The charges are 1,672,515 and 15,386,385 at ranks eight and nine. This excludes every assignment constant on the added exteriors and zero on the other exteriors. In particular it excludes both examples and all the mixtures above.

## Varying the exterior weights

At ranks eight and nine let R_t be the last r players of [n−t]. Group exterior teams by the number t of labels after their maximum, capping t at six. Put N_t equal to the group size. For t<6 this is C(n−4−t,r−1), and N_6=C(n−9,r). The four-copy test forces x(R_0)=x(R_1)=0. Write L for the sum of N_t x(R_t) over the seven groups. The first two groups can thus be merged for the constant-weight test.

The certificates prove h≥1.0009 L at rank eight and h≥1.002 L at rank nine. In particular any weights constant within each exterior group satisfy the target. More generally shifted weights have x(R_t) as the minimum in each group, so e−L is precisely the total exterior weight above those minima. A strict improvement requires e−L>0.0009 L or e−L>0.002 L respectively. These are sufficient margins from the certificates, with no claim of optimality. An exterior group can have a zero minimum and substantial mass. That gap remains open.

Here is the verification rule for `flow8.txt` and `flow9.txt`. A row i b j c t w uses interior cells (i,b) and (j,c). The first coordinate counts centres, the second is a bit mask on the last six players, low bit for player n. Cell size is C(3,i) C(n−9,r−i−popcount(b)).

* Equal cells denote a single A and three copies of R_t. Otherwise choose one A and B from the respective cells and two copies of R_t. Deal uniformly disjoint centre subsets and uniformly disjoint subsets of the middle n−9 positions. These fit since i+j≤3 for distinct cells and the middle has at least 2r positions. Each marginal is uniform.
* Before R_t starts, the teams other than R_t are disjoint there, since the last six positions start no earlier than R_t. During R_t the demand minus prefix length increases. From its endpoint onward, the deadline is equivalent to having at least s−1 occurrences in the last s positions for every 0≤s≤t. The checker tests these suffixes using the masks.
* Therefore the sum of the mean deficits of the distinct interior cells is at least x(R_t). Multiply by w and sum. The checker verifies that each cell is used at most its size and each group gets at least the claimed multiple of N_t.

Run `python3 charge.py` to verify the integer certificates found by linear programming. The coupling and counting arguments are written proofs. Lean checks the abstract support and graph arguments, and Isabelle checks the profile and clique results. Neither prover is claimed to verify the entire extremal calculation.

## One further split

The additional certificates `extra8.txt` and `extra9.txt` use exactly the same rule with seven final positions instead of six and middle size n−10. Split the last group into t=6 and t≥7, using R_7 for the latter. Its size is C(n−10,r). Calling the refined sum L' gives

    h ≥ L' + 2 sum_{t=2,...,7} x(R_t).

For shifted weights L'−L=C(n−10,r)(x(R_7)−x(R_6))≥0. Both bounds apply, so one can take their maximum. This excludes assignments constant on the refined exterior groups with arbitrary interior weights. The additional two units per coefficient were requested in the search to allow rounding and have no asserted optimality.
