import Delay
import Front
namespace Positive

-- A seed-2 return would already produce two different diagonal prefixes.
theorem slow {u c k : Nat} (size : (c+k*u+2)^k*2 < 2^u)
    (i : Nat) (hi : i<k*u) : r (2^u+c) 2 (i+1) ≠ 1 := by
  let m := 2^u+c
  have sm : 0 < m ∧ m ≤ m+1 := by unfold m; have := Nat.two_pow_pos u; omega
  intro one
  have eq := (meet_iff m 2 m i (by omega)).mpr ⟨i,by omega,one⟩
  obtain ⟨j,b,a⟩ := (meet_iff m m 2 i rfl).mp eq.symm
  have same := (Delay.delay size (oriented m m sm (fun _ => false))
    (oriented m m sm (fun _ => true))).1 j (by omega)
  simp [word,orient,a] at same

theorem fastClass (c D : Nat) (hc : c < 2^20) :
    ∃ m u, D < m ∧ m % 2^20=c ∧ m+u=2^u ∧ 20 ≤ u ∧
      (∀ i, i+1<u → r m 2 i=2^(i+1)) ∧ r m 2 (u-1)=1 := by
  let u := (D+2)*2^20-c
  have a : D+20 ≤ u := by unfold u; omega
  have b : (u+c)%2^20=0 := by unfold u; omega
  have z : u-1 < 2^(u-1) := Nat.lt_two_pow_self
  have p : 2^(u-1)*2 = 2^u := by rw [← Nat.pow_succ, show (u-1).succ=u by omega]
  have j : 20 ≤ u := by omega
  exact ⟨2^u-u,u,by omega,sameClass j hc b,by omega,j,fast (by omega) (by omega) (by omega)⟩
end Positive
#print axioms Positive.slow
#print axioms Positive.fastClass
