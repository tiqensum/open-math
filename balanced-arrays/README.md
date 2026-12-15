# Balanced four-column arrays through 180 rows

Count binary arrays with n rows and four columns, at most two ones per row and exactly k ones in each column. Let the coefficient of qᵏ in Pₙ count those arrays. For example P₂ = 1 + 6q because the four ones must split evenly between the two rows when k = 1.

**Finite result.** For 2 ≤ n ≤ 180, Pₙ has simple negative roots. The roots of consecutive polynomials strictly interlace for 2 ≤ n < 180. The general case remains open in this work.

## Reproduce the checks

Run `python3 verify.py` from this directory with Python 3.11 or later and assertions enabled. The verifier compares all 8,281 coefficients from rows 0 through 180 against a direct binomial sum, then reports success only if the row hashes and transition counts match [the certificate record](expected.json).

Start with the single root of P₂. Each step finds disjoint sign-changing brackets for the next polynomial in the alternating gaps between the previous brackets, including the necessary outside gaps. Their number equals the degree. Each must therefore contain one simple root. The verifier bounds polynomial values by outward integer rounding and falls back to exact rational evaluation whenever the interval contains zero. The signs establish the result. The hashes help detect changes.

Run `python3 check_obstructions.py` separately with SymPy 1.14.0. A permutation component at n = 8 gives 1 + 62q + 225q² + 216q³ + q⁴ with two nonreal roots. This rules out an argument requiring every component to be real-rooted. P₈ itself passes. The second example exhibits a negative minor of a tensor square.

## Credit

We study the U(2,4) case of the [balanced arrays conjecture recorded by Per Alexandersson](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). Credit [RealRooted issue 2005](https://github.com/PerAlexandersson/RealRooted/issues/2005) for the state recurrence and matching-count reductions used in the auxiliary checks. This release draws on our November 26, 2026 computations. We make no priority claim.

## Licensing

Tiqen Open Mathematics, 2026. AI assisted the derivations, implementation and writing. Original source code is available under [Apache-2.0](LICENSE). Documentation and any certificate data are available under [CC BY 4.0](LICENSE-CC-BY). Cite the version used via [CITATION.cff](CITATION.cff).
