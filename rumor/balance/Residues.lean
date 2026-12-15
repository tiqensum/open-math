import Criterion
namespace Positive
theorem mod16 (m x i : Nat) (ret : r m x (i+4) = 1) :
    (m+i+4)%16 = 11 ∨ (m+i+4)%16 = 15 := by
  rw [r,r,r,r] at ret
  split at ret <;> split at ret <;> split at ret <;> split at ret <;> omega
end Positive
#print axioms Positive.mod16

namespace Positive
def den (n x i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*den n x i k + if carry n x (i+k) then 1 else 0
def off (n x i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*(off n x i k + den n x i k)

theorem carryIdentity (n x i k : Nat) (small : 0 < x ∧ x ≤ n+1) :
    r n x (i+k) + (n+i+k)*den n x i k =
    2^k*r n x i + off n x i k := by
  induction k with
  | zero => simp [den,off]
  | succ k ih =>
    have step := (greedy n x small).2.2 (i+k)
    rw [Nat.add_succ,den,off,Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (n+i+(k+1)) 2,
        show n+i+(k+1) = n+i+k+1 by omega, Nat.add_mul, Nat.one_mul]
    cases c : carry n x (i+k) <;> simp [c] at step ⊢ <;> omega
end Positive
#print axioms Positive.carryIdentity

namespace Positive
theorem criterionBits (n x i k : Nat) (small : 0 < x ∧ x ≤ n+1)
    (large : n+i+k+1 < 2^k) :
    r n x (i+k) = 1 ↔ (1+(n+i+k)*den n x i k) % 2^k = off n x i k % 2^k := by
  have s := carryIdentity n x i k small
  have a := congrArg (fun t => t % 2^k) s
  simp only [Nat.add_mod (2^k*r n x i), Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at a
  constructor
  · intro h; rw [h] at a; exact a
  · intro h
    have b := bound n x small (i+k)
    let v := (n+i+k)*den n x i k
    let u := r n x (i+k)
    have eq : (u+v) % 2^k = (1+v) % 2^k := a.trans h.symm
    have z := Nat.mod_add_div (u+v) (2^k)
    have y := Nat.mod_add_div (1+v) (2^k)
    change 0 < u ∧ u ≤ i+k+n+1 at b
    change u = 1
    by_cases e : (u+v)/2^k ≤ (1+v)/2^k
    · have := Nat.mul_le_mul_left (2^k) e
      omega
    · have m := Nat.mul_le_mul_left (2^k) (show (1+v)/2^k+1 ≤ (u+v)/2^k by omega)
      rw [Nat.mul_add,Nat.mul_one] at m
      omega
end Positive
#print axioms Positive.criterionBits
