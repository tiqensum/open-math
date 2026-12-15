import Std
/- Doubled arithmetic for a greedy packing argument. M is a single-pool cost, V a selection volume and I the pair overlap per centre. The selection inequality is a hypothesis. -/

namespace FourTeams.Packing

def Pass (M I e t : Nat) := 2 * (t * M) < 2 * e + 3 * (t * (t - 1)) * I

theorem nextReady {M V I e t : Nat} (hV : V < M)
    (hI : 3 * (t - 1) * I ≤ 2 * (M - V)) (hp : Pass M I e t) :
    t * V < e := by
  have mul := Nat.mul_le_mul_left t hI
  unfold Pass at hp
  have ident : 3 * (t * (t-1)) * I = t * (3 * (t-1) * I) := by ac_rfl
  rw [ident] at hp
  have rhs : t * (2 * (M-V)) = 2 * (t*M - t*V) := by
    rw [← Nat.mul_sub]; ac_rfl
  rw [rhs] at mul
  have hh := Nat.mul_le_mul_left t (Nat.le_of_lt hV)
  omega

theorem packing {M V I e : Nat} (hV : V < M) (he : M < e)
    (rule : ∀ t : Nat, 0 < t → (t-1)*V < e → Pass M I e t)
    (T : Nat) (hT : 2 ≤ T) (hI : 3 * (T - 2) * I ≤ 2 * (M - V)) :
    Pass M I e T := by
  induction T with
  | zero => omega
  | succ t ih =>
    apply rule (t+1) (by omega)
    rw [Nat.add_sub_cancel]
    by_cases ht : t = 1
    · subst t; rw [Nat.one_mul]; omega
    have step := Nat.mul_le_mul_right I (Nat.mul_le_mul_left 3
      (show t - 2 ≤ t+1 - 2 by omega))
    apply nextReady hV _ (ih (by omega) (Nat.le_trans step hI))
    rw [show t+1-2=t-1 by omega] at hI
    exact hI
#print axioms packing
end FourTeams.Packing
