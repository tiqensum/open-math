import Criterion
namespace Positive.Delay
def count (w : Nat → Bool) : Nat → Nat
 | 0 => 0
 | i+1 => 2*count w i + if w i then 1 else 0

theorem estimate (n B C : Nat) (w : Nat → Bool) (i : Nat)
    (lo : B < n+1) (hi : n+i ≤ B+C) :
    (B+1)*count w i ≤ weighted n w i ∧ weighted n w i ≤ (B+C)*count w i := by
  induction i with
  | zero => simp [count,weighted]
  | succ i ih =>
    have a := ih (by omega)
    rw [weighted,count,Nat.mul_add,Nat.mul_add (B+C),Nat.mul_left_comm (B+1) 2,
      Nat.mul_left_comm (B+C) 2]
    cases e : w i <;> simp [e] <;> omega

theorem swap {n y u C : Nat} {w : Nat → Bool} {s : Nat → Nat}
    (p : Path n y w s) (lo : 2^u < n+1) (hi : n+u ≤ 2^u+C)
    (small : (C+2)*y < 2^u) (pos : 2 ≤ y) :
    count w u + 1 = y ∧ 2 ≤ u+n+2-s u ∧ u+n+2-s u ≤ (C+2)*y := by
  have a := estimate n (2^u) C w u lo hi
  have e := telescope p u
  have b := p.2.1 u
  have lt : count w u < y := by
    by_cases h : y ≤ count w u
    · have f := Nat.mul_le_mul_left (2^u) h
      rw [Nat.add_mul, Nat.one_mul] at a
      omega
    omega
  have t := Nat.mul_le_mul_left C (show count w u + 1 ≤ y from lt)
  rw [Nat.mul_add,Nat.mul_one] at t
  rw [Nat.add_mul] at small
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at a
  have h : count w u + 1 = y := by
    by_cases h : count w u + 2 ≤ y
    · have f := Nat.mul_le_mul_left (2^u) h
      rw [Nat.mul_add] at f
      omega
    omega
  have d : 2^u * y = 2^u * count w u + 2^u := by
    rw [← h,Nat.mul_add,Nat.mul_one]
  rw [Nat.add_mul]; omega
end Positive.Delay
namespace Positive.Delay
theorem same {w v : Nat → Bool} {u : Nat} (h : count w u = count v u) (i : Nat) (le : i < u) :
    w i = v i := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [count,count] at h
    by_cases e : i=u
    · subst i
      cases a : w u <;> cases b : v u <;> simp [a,b] at h ⊢ <;> omega
    apply ih _ (by omega)
    split at h <;> split at h <;> omega

def rev (w : Nat → Bool) (u i : Nat) := !(w (u+i))
def refl (n u : Nat) (s : Nat → Nat) (i : Nat) := u+i+n+2-s (u+i)

theorem switch {n y : Nat} {w : Nat → Bool} {s : Nat → Nat} (p : Path n y w s) (u : Nat) :
    Path (n+u) (u+n+2-s u) (rev w u) (refl n u s) := by
  refine ⟨rfl,fun i => ?_,fun i => ?_⟩
  · unfold refl; omega
  have a := p.2.1 (u+i)
  have b := p.2.1 (u+i+1)
  have d := p.2.2 (u+i)
  unfold rev refl
  rw [← Nat.add_assoc u i 1]
  cases e : w (u+i) <;> simp [e] at d ⊢ <;> omega

theorem blocks {n y u C k : Nat} {w v : Nat → Bool} {s t : Nat → Nat}
    (p : Path n y w s) (q : Path n y v t)
    (lo : 2^u ≤ n) (hi : n+k*u ≤ 2^u+C)
    (small : (C+2)^k * y < 2^u) (pos : 2 ≤ y) :
    (∀ i, i < k*u → w i = v i) ∧ 2 ≤ s (k*u) ∧ s (k*u) ≤ k*u+n := by
  induction k generalizing n y w v s t with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,p.1]
    rw [Nat.pow_zero,Nat.one_mul] at small
    exact ⟨by omega,by omega,by omega⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hi ⊢
    rw [Nat.pow_succ,Nat.mul_assoc] at small
    have h : (C+2)*y < 2^u := by
      have a := Nat.mul_le_mul_right ((C+2)*y) (Nat.pow_pos (show 0 < C+2 by omega) (n:=k))
      omega
    have d := swap p (show 2^u < n+1 by omega) (show n+u ≤ 2^u+C by omega) h pos
    have e := swap q (show 2^u < n+1 by omega) (show n+u ≤ 2^u+C by omega) h pos
    have pre : ∀ i, i < u → w i = v i := same (by omega)
    have se (j : Nat) (hj : j ≤ u) : s j = t j := by
      induction j with
      | zero => rw [p.1,q.1]
      | succ j ind =>
        have a := p.2.2 j
        rw [pre j hj,ind (by omega)] at a
        have b := q.2.2 j
        omega
    have q' := switch q u
    rw [←se u (by omega)] at q'
    have a := Nat.mul_le_mul_left ((C+2)^k) d.2.2
    have recu := ih (switch p u) q' (by omega) (by omega) (by omega) d.2.1
    obtain ⟨ag,b,c⟩ := recu
    unfold refl at b c
    rw [Nat.add_comm u (k*u)] at b c
    refine ⟨fun i h' => ?_,by omega,by omega⟩
    by_cases a : i < u
    · exact pre i a
    have d := ag (i-u) (by omega)
    unfold rev at d
    rw [Nat.add_sub_of_le (by omega)] at d
    simpa using d
end Positive.Delay

namespace Positive.Delay

theorem delay {u c k : Nat}
    (size : (c+k*u+2)^k*2 < 2^u)
    {w v : Nat → Bool} {s t : Nat → Nat}
    (p : Path (2^u+c) (2^u+c) w s) (q : Path (2^u+c) (2^u+c) v t) :
    (∀ i, i < k*u → w i = v i) ∧
    (∀ j, j ≤ k*u → 0 < s j) := by
  have a := switch p 0
  have b := switch q 0
  simp only [Nat.add_zero,Nat.zero_add,p.1,q.1,Nat.add_sub_cancel_left] at a b
  obtain ⟨ag,left,right⟩ := blocks a b (by omega) (by omega) size (by omega)
  refine ⟨fun i le => ?_, fun j le => ?_⟩
  · simpa [rev] using ag i le
  · simp [refl] at right
    apply Classical.byContradiction
    intro h
    have grow (i : Nat) : s (j+i) = 0 := by
      induction i with
      | zero => simp; omega
      | succ i ih =>
        have d := p.2.2 (j+i)
        change s (j+i+1) = 0
        split at d <;> omega
    have stop := grow (k*u-j)
    rw [Nat.add_sub_of_le le] at stop
    omega
end Positive.Delay
#print axioms Positive.Delay.delay

namespace Positive.Delay
-- u = 2^h, k = floor((u-2)/(3h)) gives a delay of order u^2/log u.
theorem size_bound {h k c : Nat} (big : 20 ≤ h) (res : c < 2^20)
    (fit : 3*h*k + 2 ≤ 2^h) :
    (c+k*2^h+2)^k*2 < 2^(2^h) := by
  have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  have kl := Nat.mul_le_mul_right k (show 1 ≤ 3*h by omega)
  have ku := Nat.mul_le_mul_right (2^h) (show k+2 ≤ 2^h by omega)
  rw [Nat.add_mul] at ku
  have upper : c+k*2^h+2 ≤ 2^(3*h) := by
    have f := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h+h ≤ 3*h by omega)
    rw [Nat.pow_add] at f
    omega
  have p := Nat.pow_le_pow_left upper k
  rw [← Nat.pow_mul] at p
  have f := Nat.pow_le_pow_right (show 0 < 2 by decide) fit
  rw [Nat.pow_succ,Nat.pow_succ] at f
  have := Nat.two_pow_pos (3*h*k)
  omega

theorem residue {h c : Nat} (big : 20 ≤ h) (res : c < 2^20) :
    (2^(2^h)+c) % 2^20 = c := by
  have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) big
  have p : 2^20 ∣ 2^(2^h) := Nat.pow_dvd_pow 2 (show 20 ≤ 2^h by omega)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd p,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt res]
end Positive.Delay
#print axioms Positive.Delay.size_bound
#print axioms Positive.Delay.residue
