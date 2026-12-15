# An exact 270° phase crossing in a fixed-scale SO(10) model

Tiqen Open Mathematics • AI-assisted research • review candidate

This modified Lean project studies whether a particular set of real equations admits a negative maximal CP phase. Start with UTZT/MaximalCP.lean, theorem UTZT.B.maximalCP. Invariant.lean checks the normalized angle. The score bounds apply to the stated inputs. This result does not establish the phase realized in nature or formalize the separate numerical paired-witness study.

Based on [Javi López’s supplement](https://github.com/Javilop/utzt-so10-maximal-cp/tree/ac21319281eceb88b4f1bc4d33c2f3f4a6602c52). The input point B here differs from the original. Changes cover the signed inputs, charged coefficient, spectral and score bounds, intermediate value argument and phase checks. MIT terms and attribution retained in LICENSE. Modifications are also offered under MIT.

## Reproduce the proof

From this directory, run `bash verify.sh` with Lean 4.36.0 and Lake on your path. The manifest pins mathlib and its dependencies. The first run needs network access for dependencies and the mathlib cache.

A clean project build passed on 15 December 2026 using the pinned dependencies and cached mathlib modules. `Audit.lean` checks that the main result uses only `propext`, `Classical.choice` and `Quot.sound`. The script checks `Invariant.lean` and `Review.lean` with warnings treated as errors and rejects `sorryAx` in the nine reviewed declarations. Independent review of the modeling assumptions is welcome.
