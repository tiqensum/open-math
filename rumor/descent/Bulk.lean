namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356
namespace OddLayers
open OMA.S_oeis_a177356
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

def Hit (t x : Nat) : Prop := ∃ k, rumorSeq 2 (2*t+1) x k = 0

def F (t x : Nat) := (4*(x % (t+1))) % (2*t+3) % (t+2)

theorem one (t x : Nat) : Hit t x ↔ Hit (t+1) (F t x) := by
  unfold Hit F
  rw [normalize t x, show t+2=t+1+1 by omega]
  rw [← normalize (t+1) (4*(x % (t+1)) % (2*t+3))]
  have hl : 2*(x % (t+1)) < 2*t+1+1 := by
    have := Nat.mod_lt x (show 0<t+1 by omega)
    omega
  have eq (k : Nat) : rumorSeq 2 (2*t+1) (x % (t+1)) (k+1+1) =
      rumorSeq 2 (2*(t+1)+1) (4*(x % (t+1)) % (2*t+3)) k := by
    rw [shiftOne, Nat.mod_eq_of_lt hl, shiftOne,
      show 2*t+1+1+1 = 2*(t+1)+1 by omega, show 2*(t+1)+1=2*t+3 by omega,
      show 2*(2*(x%(t+1))) = 4*(x%(t+1)) by omega]
  constructor
  · rintro ⟨_|k,h⟩
    · change x%(t+1) = 0 at h
      exact ⟨0, by simp [rumorSeq,h]⟩
    cases k with
    | zero =>
      rw [shiftOne, Nat.mod_eq_of_lt hl] at h
      change 2*(x%(t+1)) = 0 at h
      have hz : x%(t+1) = 0 := by omega
      exact ⟨0, by simp [rumorSeq,hz]⟩
    | succ k => exact ⟨k, by rw [← eq]; exact h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1+1, by rw [eq]; exact h⟩

def walk (t x : Nat) : Nat → Nat
  | 0 => x
  | d+1 => F (t+d) (walk t x d)

theorem transfer (t x d : Nat) : Hit t x ↔ Hit (t+d) (walk t x d) := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih => exact ih.trans (one _ _)

def Gap (t d y : Nat) : Prop :=
  (∃ r, r ≤ t+1 ∧ walk (t+1) r d = y) ∧
  (∀ s, s ≤ t → walk (t+1) (F t s) d ≠ y)

theorem reduced (start : Nat) (depth : Nat → Nat) :
    (∀ t, start ≤ t → ∀ x, Hit t x) ↔
    (∀ r, r ≤ start → Hit start r) ∧
    (∀ t, start ≤ t → ∀ y, Gap t (depth t) y → Hit (t+1+depth t) y) := by
  constructor
  · intro h
    exact ⟨fun r _ => h start (by omega) r, fun t ht y _ => h _ (by omega) y⟩
  rintro ⟨base, step⟩ t ht x
  induction t generalizing x with
  | zero =>
    have he : start = 0 := by omega
    subst start
    exact (normalize 0 x).mpr (base _ (by omega))
  | succ t ih =>
    apply (normalize (t+1) x).mpr
    let r := x % (t+1+1)
    have hr : r ≤ t+1 := Nat.lt_succ.mp (Nat.mod_lt x (by omega))
    by_cases a : start = t+1
    · subst start; exact base _ hr
    apply (transfer (t+1) r (depth t)).mpr
    by_cases p : ∃ s, s ≤ t ∧ walk (t+1) (F t s) (depth t) = walk (t+1) r (depth t)
    · obtain ⟨s,_,e⟩ := p
      rw [← e]
      exact (transfer _ _ _).mp ((one t s).mp (ih (by omega) s))
    · exact step t (by omega) _ ⟨⟨r,hr,rfl⟩, fun s hs e => p ⟨s,hs,e⟩⟩
end OddLayers
#print axioms OddLayers.reduced

namespace OddLayers
open OMA.S_oeis_a177356

-- A finite computation on one complete layer covers all earlier layers.
theorem frontier (top : Nat) (cert : ∀ r, r ≤ top → Hit top r)
    (n x : Nat) (hn : n ≤ 2*top+1) : ∃ k, rumorSeq 2 n x k = 0 := by
  have oddBelow (t y : Nat) (h : t ≤ top) : Hit t y := by
    apply (transfer t y (top-t)).mpr
    rw [show t+(top-t)=top by omega]
    apply (normalize top _).mpr
    exact cert _ (Nat.lt_succ.mp (Nat.mod_lt _ (by omega)))
  by_cases h : n % 2 = 1
  · rw [show n = 2*(n/2)+1 by omega]
    exact oddBelow _ _ (by omega)
  obtain ⟨k,hk⟩ := oddBelow (n/2) (2*x % (n+1)) (by omega)
  exact ⟨k+1, by rw [show 2*(n/2)+1 = n+1 by omega] at hk; rw [shiftOne]; exact hk⟩

theorem simultaneous (top d : Nat) (hc : ∀ r, r ≤ top → walk top r d = 0)
    (n x : Nat) (hn : n ≤ 2*top+1) : ∃ k, rumorSeq 2 n x k = 0 := by
  apply frontier top _ n x hn
  intro r hr
  apply (transfer top r d).mpr
  rw [hc r hr]
  exact ⟨0,rfl⟩

end OddLayers
#print axioms OddLayers.simultaneous
