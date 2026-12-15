import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Credit: @Dash-bee (TIQEN Open Math). Apache-2.0
-- At modulus 2t+1 the next transition identifies seeds modulo t+1.
-- Only representatives with no predecessor in the previous layer remain.
namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R2
open OMA.S_oeis_a177356

def H1 : Prop := ∀ t : Nat, 27 < t → t % 4 ≤ 1 →
    ∃ m : Nat, rumorSeq 2 (2*t+1) (t-2) m = 0

def H2 : Prop := ∀ t r : Nat, 27 < t → 0 < r → r ≤ t →
    ((t % 4 = 0 ∧ r % 4 = 1) ∨ (t % 4 = 2 ∧ r % 4 = 2) ∨
     (t % 4 = 3 ∧ 2 ≤ r % 4)) →
    ∃ m : Nat, rumorSeq 2 (2*t+1) r m = 0

set_option maxHeartbeats 2000000 in
theorem classify (t r : Nat) (hr : 0 < r) (le : r ≤ t)
    (hp : ∀ s, s < t → 4*s % (2*t+1) % (t+1) ≠ r) :
    (2 < t ∧ t % 4 ≤ 1 ∧ r = t-2) ∨
    ((t % 4 = 0 ∧ r % 4 = 1) ∨ (t % 4 = 2 ∧ r % 4 = 2) ∨
     (t % 4 = 3 ∧ 2 ≤ r % 4) ∨ (t = 1 ∧ r = 1)) := by
  have skip (y : Nat) (hy : y < 2*t+1) (e : y % (t+1) = r) (k : Nat) :
      4*k ≠ y ∧ (4*k ≠ y+2*t+1 ∨ t ≤ k) := by
    constructor
    · intro h
      apply hp k (by omega)
      rw [h, Nat.mod_eq_of_lt hy, e]
    · by_cases h : 4*k = y+2*t+1
      · right
        apply Nat.le_of_not_gt; intro bad
        apply hp k bad
        rw [h, Nat.add_assoc y, Nat.add_mod_right, Nat.mod_eq_of_lt hy, e]
      · exact Or.inl h
  have a := skip r (by omega) (Nat.mod_eq_of_lt (by omega))
  have a0 := (a (r/4)).1
  have a1 := (a (r/4+2*(t/4)+1)).2
  have a2 := (a (r/4+2*(t/4)+2)).2
  by_cases h : r < t
  · have b := skip (r+(t+1)) (by omega) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show r < t+1 by omega)])
    have b1 := (b (r/4+t/4+1)).1
    have ht : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    have hz : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 := by omega
    clear a1 a2
    rcases ht with ht|ht|ht|ht <;> rcases hz with hz|hz|hz|hz
    · omega
    · omega
    · have q := (b (r/4+3*(t/4)+1)).2; omega
    · omega
    · omega
    · have q := (a (r/4+2*(t/4)+1)).2; omega
    · omega
    · have q := (b (r/4+3*(t/4)+2)).2; omega
    · omega
    · omega
    · omega
    · have q := (a (r/4+2*(t/4)+2)).2; omega
    · omega
    · have q := (a (r/4+2*(t/4)+2)).2; omega
    · omega
    · omega
  · omega

theorem shiftOne (n x k : Nat) :
    rumorSeq 2 n x (k+1) = rumorSeq 2 (n+1) (2*x % (n+1)) k := by
  induction k with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ k ih =>
    rw [rumorSeq, ih, rumorSeq, show k+1+1+n = k+1+(n+1) by omega]

theorem normalize (t x : Nat) :
    (∃ k, rumorSeq 2 (2*t+1) x k = 0) ↔
    (∃ k, rumorSeq 2 (2*t+1) (x % (t+1)) k = 0) := by
  have eq : 2*x % (2*t+1+1) = 2*(x % (t+1)) % (2*t+1+1) := by
    rw [show 2*t+1+1 = 2*(t+1) by omega, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  constructor
  · rintro ⟨_|k,h⟩
    · change x = 0 at h
      exact ⟨0, by simp [rumorSeq,h]⟩
    · exact ⟨k+1, by rw [shiftOne, ← eq, ← shiftOne]; exact h⟩
  · rintro ⟨_|k,h⟩
    · change x % (t+1) = 0 at h
      exact ⟨1, by rw [shiftOne, eq, h]; simp [rumorSeq]⟩
    · exact ⟨k+1, by rw [shiftOne, eq, ← shiftOne]; exact h⟩

def H3 : Prop := ∀ r : Nat, 0 < r → r ≤ 27 → ∃ m : Nat, rumorSeq 2 55 r m = 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a177356_R1_H1_R1.H2 := by
  intro edge bulk base
  have allOdd (t x : Nat) (large : 27 ≤ t) : ∃ m, rumorSeq 2 (2*t+1) x m = 0 := by
    induction t generalizing x with
    | zero => omega
    | succ t ih =>
      apply (normalize (t+1) x).mpr
      let r := x % (t+1+1)
      change ∃ m, rumorSeq 2 (2*(t+1)+1) r m = 0
      have hr : r < t+1+1 := Nat.mod_lt _ (by omega)
      by_cases z : r = 0
      · exact ⟨0, by simp [rumorSeq,z]⟩
      by_cases start : t+1 = 27
      · rw [start]
        exact base r (by omega) (by omega)
      by_cases p : ∃ s, s < t+1 ∧ 4*s % (2*(t+1)+1) % (t+1+1) = r
      · obtain ⟨s,hs,e⟩ := p
        rw [← e]
        apply (normalize (t+1) _).mp
        by_cases sz : s = 0
        · exact ⟨0, by simp [rumorSeq,sz]⟩
        obtain ⟨_|k,hk⟩ := ih s (by omega)
        · exact False.elim (sz hk)
        rw [shiftOne, Nat.mod_eq_of_lt (show 2*s < 2*t+1+1 by omega)] at hk
        cases k with
        | zero => change 2*s = 0 at hk; omega
        | succ k =>
          rw [shiftOne, show 2*t+1+1+1 = 2*(t+1)+1 by omega, show 2*(2*s) = 4*s by omega] at hk
          exact ⟨k,hk⟩
      · have noPrev : ∀ s, s < t+1 → 4*s % (2*(t+1)+1) % (t+1+1) ≠ r :=
          fun s hs he => p ⟨s,hs,he⟩
        rcases classify (t+1) r (by omega) (by omega) noPrev with ⟨ht,hc,he⟩ | h
        · rw [he]; exact edge _ (by omega) hc
        · exact bulk _ _ (by omega) (by omega) (by omega) (by omega)
  intro n x hn _ _
  by_cases h : n % 2 = 1
  · rw [show n = 2*(n/2)+1 by omega]
    exact allOdd _ _ (by omega)
  obtain ⟨k,hk⟩ := allOdd (n/2) (2*x % (n+1)) (by omega)
  exact ⟨k+1, by rw [show 2*(n/2)+1 = n+1 by omega] at hk; rw [shiftOne]; exact hk⟩
end OMA.R_oeis_a177356_R1_H1_R1_H2_R2
