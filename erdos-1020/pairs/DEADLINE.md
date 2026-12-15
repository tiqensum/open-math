# Deadline tests and support inequalities

The deadline test in [López's work](https://github.com/Javilop/erdos-1020-six-sets) extends directly to an arbitrary number of slots. Here is a self-contained Lean proof, independent of rank or ground set size. This note claims no priority.

Use labels beginning at zero. For a team A write d(A,t) for its number of players below t. Allow repeated copies of teams. A list of requests can be packed by moving each slot weakly left, with all assigned players distinct, **if and only if**

    sum over requests A of d(A,t) ≤ t for every t.

Necessity counts the distinct assigned labels below t. For sufficiency, with n+1 slots there must be a requested label at least n, or the test at t=n would fail. Remove that slot. The remaining requests still pass. Assign them recursively using only labels below n and give the removed slot label n.

Represent a family by a predicate on lists accepting every ordering of a team. A shifted family accepts every distinct assignment obtained by moving the slots of one accepted team weakly left. This is the closure convention in the formal statement. It agrees with ordinary shifting on unordered sets. Indeed, sorting the old and new labels gives coordinatewise domination by counting prefix demands. Replace the first differing old label by the corresponding smaller new label and iterate. This interpretation of sets by lists is external to the file.

For a shifted family with no matching of size n, choose p copies of A and q copies of B with p+q=n. If

    p d(A,t) + q d(B,t) ≤ t for every t,

then the membership indicators satisfy x(A)+x(B)≤1. If both requests were admitted, the packing would give a matching. For four teams it suffices to test multiplicities (1,3), (2,2), (3,1) together with the one-team zero tests. More generally, for a feasible list supported on S, at least one request is absent, so the sum of the membership indicators on S is at most |S|−1. Multiplicity enters the prefix test, while each distinct team need only appear once in the support sum.

Run `lean Deadline.lean` with Lean 4.19.0 and Std. The file proves the following.

- `exactTest` and `pairTest` prove the packing equivalence for arbitrary lists and for repeated pairs.
- `conflict` regroups an actual assignment into disjoint accepted teams if every request is admitted.
- `pairBound` and `supportBound` prove the indicator inequalities for pairs and arbitrary covering lists, including deduplicated supports.
- `iffNoMatching` characterizes the no-matching condition exactly for shifted Boolean families by excluding all feasible request lists.

The equivalence concerns Boolean families. It does not characterize the convex hull of their indicator vectors. AI-assisted proof. Code under Apache-2.0 and text under CC BY 4.0.

## Cliques and odd cycles

Make each team a vertex and join teams when some two multiplicities summing to n pass the deadline test. For a clique of such conflicts at most one vertex can belong. For any cycle of length L the sum of the indicators is at most floor(L/2), by summing edge bounds and rounding down. Even when every edge inequality is imposed on fractional values, these additional inequalities can cut off fractional assignments.

For example, on 4r+1 players with **one-based labels**, let A_j consist of labels 3j through 4j−1 together with the final r−j labels, for 1≤j≤r. Each team alone overloads the four-copy test at prefix 4j−1. But A_i plus three copies of A_j passes for i<j. Before 3j only the single team contributes. During the j-th interval the demand minus prefix length increases. At t=4j−1, A_i contributes max(i,r−(4r+1−t))≤j−1, accounting even for a possible overlap with its final segment. Thus the total demand is at most 4j−1. From there until the final segment of A_j, at most one occurrence is added per label. During the final segment the excess increases to −1 at the end. This proves the prefix test everywhere.

Give weight one half to every team overloading its four-copy test and zero elsewhere. This is monotone under shifts, satisfies each single-team zero and every pair inequality, and violates the clique bound on the A_j for r≥3. This example demonstrates a strict strengthening. It makes no claim about the total extremal objective.

Build with `lean -o Deadline.olean Deadline.lean` followed by `LEAN_PATH=. lean Graph.lean`. Theorems `clique` and `cycle` in Graph.lean establish the general cuts. The example is a written argument.
