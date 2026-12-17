# TIQEN Open Mathematics dangler register

Current as of 17 December 2026. This file lists open mathematical targets and separates them from review or release work.

## Live mathematical fronts

| ID | Project | Exact missing statement | What would close or unlock it | Strongest current reduction | Best next attack |
|---|---|---|---|---|---|
| `OM-RUMOR-01` | Binary rumor / A177356 | Prove that every fixed natural start of `z(i+1)=2z(i) mod (n+i+1)` reaches zero, or construct a fixed infinite survivor. | The base-two termination question. | Edge family removed; starts through 100,000,001 have finite decompositions; any survivor needs exponentially many carry patterns. | Turn the exponential-pattern requirement into a contradiction for one fixed start, not a family whose start changes with scale. |
| `OM-RUMOR-02` | Erdős #261 finite part | Prove every eligible integer target has a finite decomposition, beyond the verified finite range. | Universal finite representability. | Two independent computations through 100,000,001 and exact Lean reductions. | Prove the remaining normalized H1/H2 family terminates; avoid another finite-range extension unless it exposes a new invariant. |
| `OM-RUMOR-03` | Erdős #261 continuum part | Prove infinitely many positive returns to 1 for a fixed rational target, or otherwise obtain continuum many expansions. | The continuum conclusion for a rational target, including the target 1 route. | Fifteen recorded returns; four common-endpoint decompositions through the verified range; exact return criterion. | Prove every member of the density-zero sufficient set is a twin case, equivalently force a second midpoint/common endpoint. |
| `OM-RC-01` | Random-cluster connectivity | Prove `AB >= ND` for every ordinary finite graph with positive activities and `0<q<1`, or give an ordinary-graph counterexample. | The universal four-terminal conditional inequality and the current route toward the original conjecture. | Proved when every interior biconnected block has at most five vertices, with no total size or cycle-rank bound. | Prove the sharp quartic/serial criterion for every graphical four-terminal module, or derive a size-independent block-transfer theorem. |
| `OM-RC-02` | Random-cluster realizability | Decide whether an abstract law violating the serial criterion can be realized by an ordinary random-cluster graph. | Converts abstract amplification examples into a graph counterexample or rules out that route. | Large graph classes and two proposed full tables are excluded; no ordinary counterexample found. | Characterize the graphical cone of four-terminal laws; test the first possible six-vertex block obstruction with certified exact separation. |
| `OM-1020-01` | Erdős #1020 | Exclude a larger four-matching-free family at the base sizes, especially `(r,n)=(8,33)` and `(9,37)`. | The shifted deletion/link induction would propagate successful base bounds to larger sizes. | Strong lower bounds on exterior teams and missing teams; four-block shifted families covered. | Convert the “many exteriors for every triple” condition into one incompatible global incidence or spectral certificate. |
| `OM-BAL-01` | Balanced four-column arrays | Prove simple negative roots and consecutive strict interlacing for every row `n`, or find a counterexample. | The all-row balanced-array conjecture in the `U(2,4)` case. | Exact certificates through row 180; componentwise real-rootedness and a tensor-minor shortcut are disproved. | Derive a Sturm/orthogonality or variation-diminishing transfer for the full recurrence; row 181 is the first computational checkpoint, not the theorem. |

## Verification and review gates

These are important, but they are not new open conjectures.

| ID | Project | Remaining gate |
|---|---|---|
| `OM-SIMPLEX-R1` | Uniform 9-simplex | End-to-end formalize the geometry, certificate coverage and positivity bridge; obtain independent review; resolve whether the application was previously published. |
| `OM-SO10-R1` | SO(10) phase | Independent review of the model assumptions and input interpretation. The fixed-input Lean existence theorem already builds. Physical realization is experimental, not a missing Lean lemma. |
| `OM-RC-R1` | Random cluster | Bring graph decompositions, graphical interpretation and the principal enumeration certificates under stronger formal or independently reproduced verification. |
| `OM-1020-R1` | Erdős #1020 | Independently review the spectral and combinatorial reductions and expand formal coverage beyond certificate arithmetic. |
| `OM-RUMOR-R1` | Binary rumor | Replace external long-run numerical premises with compact independently checkable certificates where practical. |

## Closed or not currently live

| Project | Disposition |
|---|---|
| Order and geometry | Closed teaching examples; no novelty claim. |
| SO(10) exact 270-degree crossing | Closed for the stated fixed-input existence theorem; review/modeling gate remains. |
| Uniform 9-simplex | Candidate mathematical argument closes the stated relative-interior question; formalization and review gates remain. |

## Anti-duplication notes

- The 36,329 residue classes, unique decompositions, midpoint recurrence and exponential carry complexity are subproblems of `OM-RUMOR-01` through `03`, not four unrelated projects.
- The 23 generating vectors, block-size restriction, rank-six scan, quartic criterion and graph realizability are subproblems of `OM-RC-01` and `02`.
- Extending a verified finite range is useful only when it reveals a reusable invariant, a compact certificate or a counterexample. It does not by itself close an unbounded target.

