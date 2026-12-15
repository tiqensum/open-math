import Free
namespace Sparse

private theorem double {a b p : Nat} (hp : 0 < p) (h : a%p=b%p) :
    a%(p*2)=b%(p*2) ∨ (a+p)%(p*2)=b%(p*2) := by
  have x := Nat.mod_lt a (show 0 < p*2 by omega)
  have y := Nat.mod_lt b (show 0 < p*2 by omega)
  have hx := Nat.mod_mod_of_dvd a (show p ∣ p*2 from Nat.dvd_mul_right _ _)
  have hy := Nat.mod_mod_of_dvd b (show p ∣ p*2 from Nat.dvd_mul_right _ _)
  rw [← Nat.mod_add_mod]
  by_cases u : a%(p*2) < p
  · rw [Nat.mod_eq_of_lt u] at hx
    by_cases v : b%(p*2) < p
    · rw [Nat.mod_eq_of_lt v] at hy; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hy
      right; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hx
    by_cases v : b%(p*2) < p
    · rw [Nat.mod_eq_of_lt v] at hy
      right; rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hy
      omega

private theorem parity {M L : Nat} {w : Nat → Bool} (h : Valid M w L) (p : 0<L) :
    M%2=1 ∧ A w L%2=1 := by
  have b (j : Nat) : B w j %2 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [B,Nat.add_mod,ih]
      split
      · cases j with
        | zero => simp
        | succ j => rw [Nat.pow_succ,← Nat.mul_assoc]; simp
      simp
  have e := congrArg (· % 2) h
  have dv : 2 ∣ 2^L := Nat.pow_dvd_pow 2 p
  simp only [Nat.mod_mod_of_dvd _ dv,b] at e
  rw [Nat.add_mod,Nat.mul_mod] at e
  by_cases a : M%2=0
  · rw [a] at e; simp at e
  by_cases c : A w L%2=0
  · rw [c] at e; simp at e
  omega

private theorem extra {L : Nat} {w : Nat → Bool} (b : Bool) :
    ∃ u, A u (L+1) = A w L + (if b then 2^L else 0) ∧
         B u (L+1) = B w L + (if b then L*2^L else 0) := by
  let u := fun i => if i=L then b else w i
  have g (i : Nat) (le : i ≤ L) : A u i = A w i ∧ B u i = B w i := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have h := ih (by omega)
      have e : u i = w i := by simp [u,show i≠L by omega]
      simp [A,B,e,h]
  have c := g L (by omega)
  refine ⟨u,?_⟩
  have e : u L = b := by simp [u]
  simp [A,B,e,c]

theorem step {M L : Nat} {w : Nat → Bool} (h : Valid M w L) (p : 0<L) :
    ∃ u, Valid M u (L+1) ∨ Valid (M+2^L) u (L+1) := by
  obtain ⟨u,a,b⟩ := extra (L:=L) (w:=w) false
  refine ⟨u,?_⟩
  simp only [Valid,a,b,Bool.false_eq_true,if_false,Nat.add_zero,Nat.pow_succ]
  rw [Nat.add_mul,← Nat.add_assoc,← Nat.add_mod_mod (1+M*A w L),Nat.mul_mod_mul_left,
      (parity h p).2,Nat.mul_one]
  exact double (Nat.two_pow_pos L) h

theorem evenStep {M L : Nat} {w : Nat → Bool} (h : Valid M w L) (p : 0<L) (e : L%2=0) :
    ∃ u, Valid M u (L+1) := by
  rcases double (Nat.two_pow_pos L) h with g|g
  · obtain ⟨u,a,b⟩ := extra (L:=L) (w:=w) false
    exact ⟨u,by simpa only [Valid,a,b,Bool.false_eq_true,if_false,Nat.add_zero,Nat.pow_succ] using g⟩
  · obtain ⟨u,a,b⟩ := extra (L:=L) (w:=w) true
    refine ⟨u,?_⟩
    simp only [Valid,a,b,if_true,Nat.pow_succ]
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.add_mod_mod (1+M*A w L),
      Nat.mul_comm M (2^L),Nat.mul_mod_mul_left,(parity h p).1,Nat.mul_one,
      ← Nat.add_mod_mod (B w L),Nat.mul_comm L (2^L),Nat.mul_mod_mul_left,e,Nat.mul_zero,Nat.add_zero]
    exact g

theorem branch {M L : Nat} {w : Nat → Bool} (h : Valid M w L) (p : 0<L) (e : L%2=0) :
    (∃ u, Valid M u (L+1)) ∧ (∃ v, Valid (M+2^L) v (L+1)) := by
  have h' : Valid (M+2^L) w L := by
    unfold Valid
    rw [Nat.add_mul,← Nat.add_assoc,Nat.add_mul_mod_self_left]
    exact h
  exact ⟨evenStep h p e,evenStep h' p e⟩
end Sparse
#print axioms Sparse.branch
#print axioms Sparse.step
