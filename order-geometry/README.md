# Order, distance and symmetry

Can an order alone tell us whether the middle point lies on a shortest path? On 0 < 1 < 2 the line metric says yes and the equilateral metric says no. Only the first is additive along that order. Even if we require additivity, doubling every distance preserves the order and changes the scale.

On two points, swapping the points preserves the discrete metric. A strict total ranking cannot respect that swap. The only swap-invariant partial order is equality. The file also proves that an isometry preserves comparisons of segment lengths.

## Reproduce the proofs

Run `lean -DwarningAsError=true OrderGeometry.lean` from this directory with Lean 4.19.0. [The source](OrderGeometry.lean) imports only Std. Its 13 axiom reports show nine results without axioms and four using subsets of propext, Classical.choice and Quot.sound. These are teaching examples. No novelty is claimed.

## Licensing

Tiqen Open Mathematics, 2026. AI assisted the derivations, implementation and writing. Original source code is available under [Apache-2.0](LICENSE). Documentation and any certificate data are available under [CC BY 4.0](LICENSE-CC-BY). Cite the version used via [CITATION.cff](CITATION.cff).
