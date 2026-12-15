import Std

/- The ordered Gram-matrix reduction only. No imported geometry or solver. -/
namespace Simplex
variable {R : Type} [LT R] [Add R] [Zero R] [Sub R]
abbrev V := Fin 10
def stable (g : V → V → R) (i : V) := ∀ j, i ≠ j → g i j < g i i

-- Natural weights act by repeated addition.
def times (x : R) : Nat → R
  | 0 => 0
  | n+1 => times x n + x

def total (f : V → R) (w : V → Nat) : List V → R
  | [] => 0
  | i::is => times (f i) (w i) + total f w is

omit [Sub R] in
theorem nonpositive (add : ∀ x y : R, ¬ 0 < x → ¬ 0 < y → ¬ 0 < x+y)
    (irr : ¬ (0:R) < 0) (f : V → R) (w : V → Nat)
    (h : ∀ i, ¬ 0 < f i) (is : List V) : ¬ 0 < total f w is := by
  have hw (i : V) (n : Nat) : ¬ 0 < times (f i) n := by
    induction n with
    | zero => exact irr
    | succ n ih => exact add _ _ ih (h i)
  induction is with
  | nil => exact irr
  | cons i is ih => exact add _ _ (hw i _) ih

-- Index 0 is a longest vector. The diagonal is sorted in decreasing order.
-- sep expresses strict separation of distinct vectors, via squared distance.
-- cert is supplied mathematically by the finite positive-definiteness checks.
theorem twoStable (g : V → V → R)
    (add : ∀ x y : R, ¬ 0 < x → ¬ 0 < y → ¬ 0 < x+y)
    (irr : ¬ (0:R) < 0)
    (sub : ∀ x y : R, (0 < x-y) ↔ y < x)
    (sorted : ∀ i j, g i i < g j j → j.val < i.val)
    (sep : ∀ i j, i ≠ j → ¬ g i j < g i i → g i i < g j j)
    (cert : ∀ p : V → V, p 0 = 0 → (∀ i, i ≠ 0 → (p i).val < i.val) →
      ∃ w : V → Nat, 0 < total (fun i => g i i - g i (p i)) w (List.finRange 10)) :
    stable g 0 ∧ ∃ i, i ≠ 0 ∧ stable g i := by
  classical
  constructor
  · intro j hj
    apply Classical.byContradiction
    intro h
    exact Nat.not_lt_zero _ (sorted 0 j (sep 0 j hj h))
  · apply Classical.byContradiction
    intro no
    have chooseParent (i : V) :
        ∃ j : V, (i = 0 → j = 0) ∧ (i ≠ 0 → j.val < i.val) ∧ ¬ g i j < g i i := by
      by_cases hi : i = 0
      · subst i
        exact ⟨0, fun _ => rfl, fun h => (h rfl).elim,
          fun h => Nat.lt_irrefl _ (sorted 0 0 h)⟩
      · apply Classical.byContradiction
        intro bad
        apply no
        refine ⟨i,hi,?_⟩
        intro j hij
        apply Classical.byContradiction
        intro h
        exact bad ⟨j,fun e => (hi e).elim,fun _ => sorted i j (sep i j hij h),h⟩
    let p := fun i => Classical.choose (chooseParent i)
    have hp (i : V) := Classical.choose_spec (chooseParent i)
    obtain ⟨w,hw⟩ := cert p ((hp 0).1 rfl) (fun i => (hp i).2.1)
    exact nonpositive add irr (fun i => g i i - g i (p i)) w
      (fun i h => (hp i).2.2 ((sub _ _).mp h)) _ hw
#print axioms twoStable
end Simplex
