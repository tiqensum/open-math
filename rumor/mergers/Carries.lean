namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Carry
open OMA.S_oeis_a177356

-- A pigeonhole lemma with a strict interval.
theorem hole (p : Nat) (f : Nat → Int) (h : ∀ i, 0 < f i ∧ f i < (p : Int)) :
    ∃ i j : Nat, i < j ∧ j < p ∧ f i = f j := by
  induction p generalizing f with
  | zero => have := h 0; omega
  | succ p ih =>
    by_cases hit : ∃ i, i < p ∧ f i = f p
    · obtain ⟨i,hi,e⟩ := hit
      exact ⟨i,p,hi,by omega,e⟩
    have hp : 0 < p := by have := h p; omega
    let g := fun i : Nat => if f i < f p then f i else f i-1
    have bounds (i : Nat) (hi : i < p) : 0 < g i ∧ g i < (p:Int) := by
      have ne : f i ≠ f p := fun e => hit ⟨i,hi,e⟩
      have := h i
      have := h p
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,ub,e⟩ := ih (fun i => g (i%p)) (fun i => bounds _ (Nat.mod_lt _ hp))
    rw [Nat.mod_eq_of_lt (show i < p by omega), Nat.mod_eq_of_lt ub] at e
    have ni : f i ≠ f p := fun e => hit ⟨i,by omega,e⟩
    have nj : f j ≠ f p := fun e => hit ⟨j,by omega,e⟩
    refine ⟨i,j,lt,by omega,?_⟩
    unfold g at e
    split at e <;> split at e <;> omega

theorem noGrowth (f : Nat → Int) (b : Int) (ub : ∀ i : Nat, f i ≤ b+i)
    (step : ∀ i, 2 * f i ≤ f (i+1)) : f 0 ≤ 0 := by
  apply Int.le_of_not_gt
  intro pos
  have big (i : Nat) : 2*i+2 ≤ f (i+1) := by
    induction i with
    | zero => have := step 0; omega
    | succ i ih => have := step (i+1); omega
  have := big b.toNat
  have := ub (b.toNat+1)
  omega

def bit (n x i : Nat) : Bool := decide (i + 1 + n ≤ 2 * rumorSeq 2 n x i)

theorem nonperiodic (n x : Nat) (live : ∀ i, rumorSeq 2 n x i ≠ 0)
    (p : Nat) (hp : 0 < p) (N : Nat)
    (periodic : ∀ i, N ≤ i → bit n x (i+p) = bit n x i) : False := by
  let z := fun i => (rumorSeq 2 n x i : Int)
  have range (i : Nat) (hi : 0 < i) : 0 < z i ∧ z i < i+(n:Int) := by
    have := live i
    unfold z
    cases i with
    | zero => omega
    | succ i =>
      have bound : rumorSeq 2 n x (i+1) < i+1+n := by
        rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
      omega
  have update (i : Nat) (hi : 0 < i) :
      z (i+1) = if bit n x i then 2*z i - (i+1+n) else 2*z i := by
    have h := range i hi
    unfold z at *
    rw [rumorSeq]
    unfold bit
    split
    · rename_i c
      have q := of_decide_eq_true c
      have e : 2 * rumorSeq 2 n x i % (i+1+n) = 2 * rumorSeq 2 n x i - (i+1+n) := by
        rw [Nat.mod_eq_sub_mod q, Nat.mod_eq_of_lt (by omega)]
      omega
    · rename_i c
      have q : ¬ i+1+n ≤ 2*rumorSeq 2 n x i := fun e => c (decide_eq_true e)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  induction p using Nat.strongRecOn generalizing N with
  | ind p ih =>
    let d := fun i => z (i+p)-z i
    have step (i : Nat) (hi : N < i) :
        d (i+1) = if bit n x i then 2*d i - p else 2*d i := by
      unfold d
      rw [show i+1+p = i+p+1 by omega, update (i+p) (by omega), update i (by omega), periodic i (by omega)]
      split <;> omega
    have bd (i : Nat) (hi : N < i) : 0 ≤ d i ∧ d i ≤ (p:Int) := by
      have low := noGrowth (fun j => -d (i+j)) (i+n+p)
        (by intro j; simp only; unfold d; have := range (i+j) (by omega); have := range (i+j+p) (by omega); omega)
        (by intro j; simp only; rw [← Nat.add_assoc, step (i+j) (by omega)]; split <;> omega)
      have high := noGrowth (fun j => d (i+j)-p) (i+n+p)
        (by intro j; simp only; unfold d; have := range (i+j) (by omega); have := range (i+j+p) (by omega); omega)
        (by intro j; simp only; rw [← Nat.add_assoc, step (i+j) (by omega)]; split <;> omega)
      simp only [Nat.add_zero] at low high
      omega
    have strict (i : Nat) (hi : N < i) : 0 < d i ∧ d i < (p:Int) := by
      have b := bd i hi
      constructor
      · apply Int.lt_of_not_ge
        intro h
        have always (j : Nat) : d (i+j) = 0 := by
          induction j with
          | zero => rw [Nat.add_zero]; omega
          | succ j ihj =>
            rw [← Nat.add_assoc]
            have u := bd (i+j+1) (by omega)
            have v := step (i+j) (by omega)
            split at v <;> omega
        have bad := noGrowth (fun j => z (i+j)) (i+n)
          (by intro j; simp only; have := range (i+j) (by omega); omega)
          (by
            intro j
            simp only
            have a := always j
            have b' := always (j+1)
            rw [← Nat.add_assoc] at b' ⊢
            rw [update _ (by omega)]
            have v := step (i+j) (by omega)
            cases eb : bit n x (i+j) <;> simp [eb] at v ⊢ <;> omega)
        simp only [Nat.add_zero] at bad
        have := range i (by omega)
        omega
      · apply Int.lt_of_not_ge
        intro h
        have always (j : Nat) : d (i+j) = p := by
          induction j with
          | zero => rw [Nat.add_zero]; omega
          | succ j ihj =>
            rw [← Nat.add_assoc]
            have u := bd (i+j+1) (by omega)
            have v := step (i+j) (by omega)
            split at v <;> omega
        have bad := noGrowth (fun j => i+(j:Int)+n-z (i+j)) (i+n)
          (by intro j; simp only; have := range (i+j) (by omega); omega)
          (by
            intro j
            simp only
            have a := always j
            have b' := always (j+1)
            rw [← Nat.add_assoc] at b' ⊢
            rw [update _ (by omega)]
            have v := step (i+j) (by omega)
            cases eb : bit n x (i+j) <;> simp [eb] at v ⊢ <;> omega)
        simp only [Nat.add_zero] at bad
        have := range i (by omega)
        omega
    obtain ⟨i,j,ij,jp,eq⟩ := hole p (fun k => d (N+1+k)) (fun k => strict _ (by omega))
    have sync (a b : Nat) (ha : N < a) (hb : N < b) (e : d a = d b) :
        bit n x a = bit n x b ∧ d (a+1) = d (b+1) := by
      have sa := step a ha
      have sb := step b hb
      have ua := strict (a+1) (by omega)
      have ub := strict (b+1) (by omega)
      cases ea : bit n x a <;> cases eb : bit n x b <;> simp [ea,eb] at sa sb ⊢ <;> omega
    have same (k : Nat) : d (N+1+i+k) = d (N+1+j+k) := by
      induction k with
      | zero => exact eq
      | succ k ihk => exact (sync _ _ (by omega) (by omega) ihk).2
    apply ih (j-i) (by omega) (by omega) (N+1+i)
    intro m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show N+1+i+k+(j-i) = N+1+j+k by omega]
    exact (sync _ _ (by omega) (by omega) (same k)).1.symm
end Carry
#print axioms Carry.nonperiodic

namespace Carry
open OMA.S_oeis_a177356

theorem termination_iff_periodic (n x : Nat) :
    (∃ k, rumorSeq 2 n x k = 0) ↔
    ∃ p N : Nat, 0 < p ∧ ∀ i, N ≤ i → bit n x (i+p) = bit n x i := by
  constructor
  · rintro ⟨k,h⟩
    have zero (j : Nat) : rumorSeq 2 n x (k+j) = 0 := by
      induction j with
      | zero => exact h
      | succ j ih => rw [← Nat.add_assoc, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
    refine ⟨1,k,by omega,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold bit
    rw [Nat.add_assoc k j 1, zero, zero]
    simp
  · rintro ⟨p,N,hp,h⟩
    apply Classical.byContradiction
    intro dead
    exact nonperiodic n x (fun i e => dead ⟨i,e⟩) p hp N h
end Carry
#print axioms Carry.termination_iff_periodic
