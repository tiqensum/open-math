import Residues
namespace Positive

theorem margin (n x i k : Nat) :
    off n x i (k+1) ≤ k * den n x i (k+1) := by
  induction k with
  | zero => simp [off,den]
  | succ k ih =>
    rw [den,off,Nat.mul_add (k+1), Nat.mul_left_comm (k+1) 2, Nat.succ_mul k]
    omega

theorem grid (n x i d L : Nat) (sm : 0 < x ∧ x ≤ n+1) (start : r n x i = 1)
    (stop : r n x (i+d) = 1) (pos : 0 < d) (le : d ≤ L) :
    ∃ u, (n+i+1)*u < 2^L ∧ 2^L ≤ (n+i+d+1)*u := by
  have b := carryIdentity n x i d sm
  rw [start,stop,Nat.mul_one] at b
  have e : (n+i+1)*den n x i d < 2^d := by
    cases d with
    | zero => omega
    | succ k =>
      have h := margin n x i k
      rw [show n+i+(k+1) = n+i+1+k by omega, Nat.add_mul] at b
      omega
  have h : 2^d ≤ (n+i+d+1)*den n x i d := by
    have p : 1 < 2^d := Nat.one_lt_two_pow (by omega)
    have z : den n x i d ≠ 0 := by
      intro he
      rw [he,Nat.mul_zero] at b
      omega
    rw [Nat.succ_mul]
    omega
  refine ⟨den n x i d * 2^(L-d),?_⟩
  have f := Nat.mul_lt_mul_of_pos_right e (Nat.two_pow_pos (L-d))
  have g := Nat.mul_le_mul_right (2^(L-d)) h
  rw [← Nat.pow_add, Nat.add_sub_of_le le, Nat.mul_assoc] at f g
  exact ⟨f,g⟩

theorem spacing (n x i d e L : Nat) (sm : 0 < x ∧ x ≤ n+1)
    (a : r n x i = 1) (b : r n x (i+d) = 1) (c : r n x (i+d+e) = 1)
    (pd : 0 < d) (pe : 0 < e) (ld : d ≤ L) (le : e ≤ L) :
    (n+i+1)*(n+i+d+1) < (d+e)*2^L := by
  obtain ⟨u,hu,bu⟩ := grid n x i d L sm a b pd ld
  obtain ⟨v,hv,bv⟩ := grid n x (i+d) e L sm b c pe le
  rw [← Nat.add_assoc n i d] at hv bv
  have diff : v+1 ≤ u := by
    by_cases bad : u ≤ v
    · have := Nat.mul_le_mul_left (n+i+d+1) bad
      omega
    omega
  have bound : n+i+1 ≤ (d+e)*v := by
    have r1 := Nat.mul_le_mul_left (n+i+1) diff
    rw [Nat.mul_succ] at r1
    rw [show n+i+d+e+1 = n+i+1+(d+e) by omega, Nat.add_mul] at bv
    omega
  have estimate := Nat.mul_le_mul_right (n+i+d+1) bound
  rw [Nat.mul_assoc,Nat.mul_comm v] at estimate
  exact Nat.lt_of_le_of_lt estimate (Nat.mul_lt_mul_of_pos_left hv (by omega))
end Positive
#print axioms Positive.spacing

namespace Positive
-- Gaps can have other returns between them. Two short gaps repel
-- even when they are far from consecutive in the ordered list.
theorem separated (n x i j d e L : Nat) (sm : 0 < x ∧ x ≤ n+1)
    (a : r n x i = 1) (b : r n x (i+d) = 1)
    (c : r n x j = 1) (f : r n x (j+e) = 1)
    (pd : 0 < d) (pe : 0 < e) (order : i+d ≤ j) (ld : d ≤ L) (le : e ≤ L) :
    (n+i+1)*(n+j+1) < (j+e-i)*2^L := by
  obtain ⟨u,hu,bu⟩ := grid n x i d L sm a b pd ld
  obtain ⟨v,hv,bv⟩ := grid n x j e L sm c f pe le
  have diff : v+1 ≤ u := by
    by_cases bad : u ≤ v
    · have := Nat.mul_le_mul (show n+i+d+1 ≤ n+j+1 by omega) bad
      omega
    omega
  have bound : n+i+1 ≤ (j+e-i)*v := by
    have r1 := Nat.mul_le_mul_left (n+i+1) diff
    rw [Nat.mul_succ] at r1
    rw [show n+j+e+1 = n+i+1+(j+e-i) by omega, Nat.add_mul] at bv
    omega
  have estimate := Nat.mul_le_mul_right (n+j+1) bound
  rw [Nat.mul_assoc,Nat.mul_comm v] at estimate
  exact Nat.lt_of_le_of_lt estimate (Nat.mul_lt_mul_of_pos_left hv (by omega))
end Positive
#print axioms Positive.separated
