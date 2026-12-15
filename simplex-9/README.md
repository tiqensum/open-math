# Can a uniform 9-simplex have just one stable facet?

**No, under the relative-interior test in the [Left to Solve statement](https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine).** This is a mathematical argument with an independently reproducible finite computation. Lean checks the conditional reduction below. The full argument has not been peer reviewed. No claim of priority.

## The change of coordinates

Translate the centroid to zero. Write the affine barycentric coordinates as

    λ_i(x) = (1 − u_i · x)/10,     i = 0,...,9.

All constants equal 1/10 by the centroid formula. The ten vectors sum to zero since the coordinates sum to one. They span the ambient space because the coordinates recover x. Hence their only linear relation up to scale is their sum, so none vanish and no two are proportional.

The supporting hyperplane opposite vertex i has equation u_i · x = 1. The orthogonal projection of zero onto it is u_i / ‖u_i‖². Testing strict positivity of all remaining barycentric coordinates gives

    facet i stable  ⇔  u_i · u_j < ‖u_i‖² for every j ≠ i.

Equivalently, the hyperplane normal to u_i through u_i exposes just that vertex of the convex hull of the u's. These ten affinely independent points carry equal masses with center zero. This is the bridge to the dimension-independent obstruction in Papp et al., Corollary 6. The calculation below handles equality explicitly without relying on any convention about degenerate equilibria.

## Independent certificate argument

Suppose only one facet is stable. For each other i choose a parent p with u_i · u_p ≥ ‖u_i‖². Indeed ‖u_p‖² ≥ ‖u_i‖² + ‖u_p − u_i‖² > ‖u_i‖², even at equality in the parent test. Thus every chain terminates at the unique stable facet. The choices form a rooted tree with root indexed 0. No claim about actual rolling trajectories is required.

For each rooted tree on ten vertices the supplied nonnegative integer weights make the following form positive definite on the zero-sum hyperplane.

    Q(x) = 2 Σ_{i=1}^9 w_i x_i (x_i − x_parent(i))

Apply Q separately to the ten entries of each Cartesian coordinate of the u's. Their sums are zero, and at least one coordinate vector is nonzero. Summing the forms gives a strictly positive number. Yet that same sum is

    2 Σ w_i (‖u_i‖² − u_i · u_parent(i)) ≤ 0.

This contradiction excludes the proposed simplex. A longest vector always gives a stable facet, so every such simplex has at least two. The argument with 10 replaced by d+1 also covers dimensions 2 through 8 using the included certificates.

## Reproduce

Run `python verify.py` with Python 3.9 or newer. It needs only the standard library and trees.json. It constructs every unordered rooted tree recursively as a sorted multiset of smaller rooted trees with total size one less. Parentheses enclose each vertex's children. Weights follow preorder excluding the root. Relabeling transports the certificate, so one representative per tree suffices.

The verifier substitutes x₀ = −Σ x_i, forms the symmetric matrix, then checks every pivot by exact rational Schur complements. Positive pivots certify positive definiteness by completing squares. Expected counts for dimensions 2 through 9 are 2, 4, 9, 20, 48, 115, 286 and 719. A zero-weight negative control must fail.

Optional generate.py uses NetworkX, NumPy and CVXPY with Clarabel to regenerate candidates in the current directory. Run it in a separate directory to preserve the supplied data. Numerical warnings occurred during candidate discovery. Only the independently checked integer certificates matter. The generator roots unrooted trees and deduplicates, unlike the verifier.

Run `python audit.py` for a second verification. It visits all 9! = 362,880 increasing parent arrays in dimension nine and compares their classes to the supplied data. Every rooted tree can be labeled in order of depth. It uses adjacent differences as a basis and integer leading minors instead of rational elimination. Both checks passed, including rejection of deliberately invalid forms.

## Lean coverage

Run `lean Reduction.lean` with Lean 4.19.0 and Std. The theorem `Simplex.twoStable` takes a Gram matrix g sorted by decreasing diagonal. It assumes elementary scalar order laws, strict growth along failed tests (sep), and a positive weighted diagonal-minus-parent sum for every decreasing parent map (cert). It proves stability at index zero and at a second index, deriving the parents by contradiction. The positive sum is half the sum of Q over coordinates, with weight zero at the root. The geometry, matrix positivity and certificate coverage are justified above and outside Lean. No end-to-end formalization is claimed.

## Attribution and scope

R. Dawson, *Monostatic simplexes*, American Mathematical Monthly 92 (1985), 541–546. See also [Domokos and Kovács, equations (5)–(6)](https://arxiv.org/abs/2103.13727) on the balanced facet vectors and tipping criterion. The argument above uses barycentric coordinates to track equality in the stated relative-interior test.

D. Papp, K. Regős, G. Domokos and S. Bozóki, [The smallest mono-unstable convex polyhedron with point masses has 8 faces and 11 vertices](https://arxiv.org/abs/2302.04252), Theorem 7 (crediting Bozóki et al., 2022), equation (1), Corollary 6 and section 2.2, [published 2023](https://doi.org/10.1016/j.ejor.2023.04.028). The dimension-free obstruction and semidefinite certificate approach are prior work. The data here were generated from scratch. The contribution offered here is a direct application to the listed facet problem and a compact reproducible check. Whether this implication was previously published is unresolved in this scan.

For a parallel use of 719 rooted trees in a different problem see [Liuning Peng, section 5](https://hexagonmath.org/pdf/2612.01593v1#page=7). We claim no priority for the tree reduction.

## Licensing

Tiqen Open Mathematics, 2026. AI assisted the derivation, implementation and writing. Original code is under [Apache-2.0](LICENSE). Documentation and certificate data are under [CC BY 4.0](LICENSE-CC-BY). See [CITATION.cff](CITATION.cff).
