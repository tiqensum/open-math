import Free
import Inverse

namespace Sparse
open Positive

theorem front (n L : Nat) (w : Nat → Bool) :
    weighted n w (L+1) = weighted (n+1) (fun i => w (i+1)) L +
      (if w 0 then (n+1)*2^L else 0) := by
  induction L with
  | zero => simp [weighted,Nat.add_comm]
  | succ L ih =>
    rw [weighted,ih,weighted,Nat.pow_succ]
    rw [show L+1+1+n=L+1+(n+1) by omega,← Nat.mul_assoc (n+1) (2^L) 2]
    cases e : w 0 <;> simp [e] <;> omega

theorem balance (n L : Nat) (w b : Nat → Bool)
    (rev : ∀ i j, i+j+1 = L → w i = b j) :
    weighted n w L + B b L = (n+L)*A b L := by
  induction L generalizing n w with
  | zero => simp [weighted,A,B]
  | succ L ih =>
    have a := ih (n+1) (fun i => w (i+1)) (by intro i j h; exact rev _ _ (by omega))
    rw [front, A, B, Nat.mul_add, rev 0 L (by omega)]
    rw [show n+1+L=n+(L+1) by omega] at a
    split
    · rw [show n+(L+1)=n+1+L by omega, Nat.add_mul (n+1) L (2^L)]
      rw [show n+(L+1)=n+1+L by omega] at a
      omega
    · simp [a]

theorem valid_iff (n L : Nat) (w b : Nat → Bool)
    (rev : ∀ i j, i+j+1=L → w i = b j) :
    Valid (n+L) b L ↔ 2^L ∣ weighted n w L + 1 := by
  have a := balance n L w b rev
  unfold Valid
  rw [← a,show 1+(weighted n w L+B b L)=weighted n w L+1+B b L by omega]
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    let u := 2^L-B b L%2^L
    have s : (B b L + u)%2^L = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))),Nat.mod_self]
    have e := congrArg (fun x => (x+u)%2^L) h
    simp only [Nat.mod_add_mod] at e
    rwa [Nat.add_assoc,← Nat.add_mod_mod (weighted n w L +1),s,Nat.add_zero] at e
  · intro h; rw [← Nat.mod_add_mod,h,Nat.zero_add]

theorem sieve_link (n L : Nat) :
    sieve n L ↔ ∃ b, Valid (n+L) b L := by
  constructor
  · rintro ⟨w,p⟩
    refine ⟨fun j => w (L-1-j),(valid_iff n L w _ ?_).mpr p⟩
    intro i j e; simp [show L-1-j=i by omega]
  · rintro ⟨b,p⟩
    refine ⟨fun i => b (L-1-i),(valid_iff n L _ b ?_).mp p⟩
    intro i j e; simp [show L-1-i=j by omega]
end Sparse
#print axioms Sparse.sieve_link
