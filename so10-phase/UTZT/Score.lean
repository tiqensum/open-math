module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum

/-!
# An interval implication for the narrow nine-term score

The input box encloses the B-variant CKM and lepton observables. The argument below proves an upper
bound throughout that box. It does not derive the box from mass matrices.
-/

@[expose] public section

namespace UTZT

/-- The diagonal score with the smaller width for each asymmetric error.
The arguments are the CKM angles 12, 23, 13 and phase in degrees,
the leptonic squared sines 12, 23, 13, and the 21 and 31 splittings in eV².
The central values and widths are those of `scores` in `src/certificate.py`. -/
noncomputable def narrowScore (a b c d p q r s t : ℝ) : ℝ :=
  ((a - 13.028) / 0.034) ^ 2 +
  ((b - 2.783) / 0.034) ^ 2 +
  ((c - 0.2408) / 0.0074) ^ 2 +
  ((d - 69.16) / 3.09) ^ 2 +
  ((p - 0.3036) / 0.0064) ^ 2 +
  ((q - 0.470) / 0.014) ^ 2 +
  ((r - 0.02249) / 0.00057) ^ 2 +
  ((s - 0.00007388) / 0.00000078) ^ 2 +
  ((t - 0.002509) / 0.000025) ^ 2

-- Bound a pull by a specified endpoint by enclosing the signed residual.
private theorem pull_bound {x lo hi y μ σ : ℝ} (hx : x ∈ Set.Icc lo hi)
    (hl : -|y - μ| ≤ lo - μ) (hu : hi - μ ≤ |y - μ|) :
    ((x - μ) / σ) ^ 2 ≤ ((y - μ) / σ) ^ 2 := by
  rw [div_pow, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ)
  exact sq_le_sq.mpr (abs_le.mpr
    ⟨hl.trans (sub_le_sub hx.1 le_rfl), (sub_le_sub hx.2 le_rfl).trans hu⟩)

-- The corner farthest from the nine central values, coordinate by coordinate.
private theorem corner_bound :
    narrowScore 13.0360706742 2.7805496668 0.2407120435 75.3733374448
      0.30236399107453 0.46677949370501 0.02254120728426
      0.00007382659853 0.00251061315815 < 4.21209 := by
  norm_num [narrowScore]

/-- Every vector in the rounded box for crossing B has narrow score below 4.21209. -/
theorem narrow_bound {a b c d p q r s t : ℝ}
    (ha : a ∈ Set.Icc 13.0360706739 13.0360706742)
    (hb : b ∈ Set.Icc 2.7805496668 2.7805496671)
    (hc : c ∈ Set.Icc 0.2407120435 0.2407120438)
    (hd : d ∈ Set.Icc 75.3733374445 75.3733374448)
    (hp : p ∈ Set.Icc 0.30236399107453 0.30236399107456)
    (hq : q ∈ Set.Icc 0.46677949370501 0.46677949370504)
    (hr : r ∈ Set.Icc 0.02254120728423 0.02254120728426)
    (hs : s ∈ Set.Icc 0.00007382659853 0.00007382659856)
    (ht : t ∈ Set.Icc 0.00251061315812 0.00251061315815) :
    narrowScore a b c d p q r s t < 4.21209 := by
  refine lt_of_le_of_lt ?_ corner_bound
  unfold narrowScore
  refine add_le_add ?_ (pull_bound ht ?_ ?_)
  refine add_le_add ?_ (pull_bound hs ?_ ?_)
  refine add_le_add ?_ (pull_bound hr ?_ ?_)
  refine add_le_add ?_ (pull_bound hq ?_ ?_)
  refine add_le_add ?_ (pull_bound hp ?_ ?_)
  refine add_le_add ?_ (pull_bound hd ?_ ?_)
  refine add_le_add ?_ (pull_bound hc ?_ ?_)
  refine add_le_add (pull_bound ha ?_ ?_) (pull_bound hb ?_ ?_)
  all_goals norm_num

end UTZT
