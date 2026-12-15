import Criterion

namespace Positive

-- A064434, with a convenient extra zeroth term.
def q : Nat → Nat
 | 0 => 0
 | i+1 => (2*q i+1) % (i+1)

theorem shiftOEIS (i : Nat) : r 0 1 i = q i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := bound 0 1 (by decide) i
    rw [r,ih,q]
    split
    · rw [Nat.mod_eq_sub_mod (show i+1 ≤ 2*q i + 1 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

-- Positive indices with q i = 0 are A064456.
theorem continuumOne : ManyInfinite 0 1 ↔ ∀ D, ∃ i, D < i ∧ q i = 0 := by
  rw [criterionInfinite 0 1 (by decide)]
  have eq (i : Nat) : r 0 1 i = 1 ↔ q i = 0 := by rw [shiftOEIS]; omega
  simp only [eq]

-- Any k distinct positive indices in A064456 give at least 2^k
-- different infinite expansions, independent of later returns.
theorem manyFromZeros {k : Nat} (t : Fin k → Nat)
    (inj : ∀ i j, t i = t j → i = j) (pos : ∀ i, 0 < t i) (zeros : ∀ i, q (t i) = 0) :
    ∃ F : (Fin k → Bool) → Nat → Bool, (∀ f, Represents 0 1 (F f)) ∧
      (∀ f g, F f = F g → f = g) ∧ ∀ f D, ∃ i, D < i ∧ F f i = true := by
  classical
  have small : 0 < 1 ∧ 1 ≤ 0+1 := by decide
  let mask := fun (f : Fin k → Bool) (j : Nat) => decide (∃ i, t i = j ∧ f i = true)
  have codeEq (f : Fin k → Bool) (i : Fin k) : mask f (t i) = f i := by
    unfold mask
    cases e : f i
    · apply decide_eq_false
      rintro ⟨j,h,hj⟩
      rw [inj j i h,e] at hj
      contradiction
    · exact decide_eq_true ⟨i,rfl,e⟩
  refine ⟨fun f => word 0 1 (mask f), fun f =>
    (represents_iff _ _ _).mpr ⟨_,oriented _ _ small _⟩,?_,?_⟩
  · intro f g e
    funext i
    have a := telescope (oriented 0 1 small (mask f)) (t i)
    have b := telescope (oriented 0 1 small (mask g)) (t i)
    change word 0 1 (mask f) = word 0 1 (mask g) at e
    rw [e] at a
    have h : value 0 1 (mask f) (t i) = value 0 1 (mask g) (t i) := by omega
    have ret : r 0 1 (t i) = 1 := by rw [shiftOEIS,zeros]
    have eq (u : Fin k → Bool) : orient 0 1 (mask u) (t i) = u i := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos i))
      rw [hj] at ret ⊢
      rw [orient,if_pos ret]; change mask u j.succ = u i; rw [← hj,codeEq]
    have hi := pos i
    unfold value at h
    rw [eq,eq,ret] at h
    cases a' : f i <;> cases b' : g i <;> simp [a',b'] at h ⊢ <;> omega
  · intro f
    apply infiniteSupport (oriented 0 1 small (mask f))
    intro i
    have a := bound 0 1 small i
    unfold value; split <;> omega
end Positive
#print axioms Positive.continuumOne
#print axioms Positive.manyFromZeros
