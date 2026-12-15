namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Weighted
open OMA.S_oeis_a177356

-- w 0 selects the first term (n+1)/2^(n+1).
def weighted (n : Nat) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2*weighted n w k + if w k then k+1+n else 0

-- Prefix error in units of 2^(-(n+k)).  The greatest possible tail
-- is (n+k+2) such units. This bracketing is equivalent to equality
-- of the limiting weighted binary expansion with x/2^n.
def Represents (n x : Nat) (w : Nat → Bool) : Prop :=
  ∀ k, weighted n w k ≤ 2^k*x ∧ 2^k*x ≤ weighted n w k + (k+n+2)

def Path (n x : Nat) (w : Nat → Bool) (r : Nat → Nat) : Prop :=
  r 0 = x ∧ (∀ k, r k ≤ k+n+2) ∧
    ∀ k, r (k+1) + (if w k then k+1+n else 0) = 2*r k

theorem telescope {n x : Nat} {w : Nat → Bool} {r : Nat → Nat}
    (h : Path n x w r) (k : Nat) : weighted n w k + r k = 2^k*x := by
  induction k with
  | zero => simp [weighted,h.1]
  | succ k ih =>
    have step := h.2.2 k
    rw [weighted,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

theorem represents_iff (n x : Nat) (w : Nat → Bool) :
    Represents n x w ↔ ∃ r, Path n x w r := by
  constructor
  · intro h
    refine ⟨fun k => 2^k*x - weighted n w k,by simp [weighted],?_,?_⟩
    · intro k; simp only; have := h k; omega
    · intro k
      simp only
      have a := h k
      have b := h (k+1)
      rw [weighted,Nat.pow_succ',Nat.mul_assoc] at b ⊢
      omega
  · rintro ⟨r,p⟩ k
    have := p.2.1 k
    rw [← telescope p k]
    omega

def carry (n x k : Nat) : Bool := decide (k+1+n ≤ 2*rumorSeq 2 n x k)

theorem bound (n x : Nat) (small : x ≤ n) (k : Nat) :
    rumorSeq 2 n x k ≤ k+n := by
  cases k with
  | zero => simpa [rumorSeq] using small
  | succ k => rw [rumorSeq]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem greedy (n x : Nat) (small : x ≤ n) :
    Path n x (carry n x) (rumorSeq 2 n x) := by
  refine ⟨rfl, fun k => by have := bound n x small k; omega, ?_⟩
  intro k
  have b := bound n x small k
  rw [rumorSeq,carry]
  by_cases h : k+1+n ≤ 2*rumorSeq 2 n x k
  · rw [if_pos (decide_eq_true h),Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [if_neg (fun e => h (of_decide_eq_true e)),Nat.mod_eq_of_lt (by omega)]
    omega

-- The last positive residual occurs at k, so the largest exponent is m+k+1.
def Ends (m k : Nat) (w : Nat → Bool) : Prop :=
  ∃ r, Path m m w r ∧ 0 < r k ∧ r (k+1) = 0

def cut (m k i : Nat) : Bool :=
  if i < k then !(carry m 2 i) else decide (i = k)

theorem dates (m k : Nat) (hm : 2 ≤ m)
    (live : ∀ i, i ≤ k → 2 ≤ rumorSeq 2 m 2 i) (w : Nat → Bool) :
    Ends m k w ↔ carry m 2 k = true ∧ rumorSeq 2 m 2 (k+1) = 2 ∧ w = cut m k := by
  have g := greedy m 2 hm
  constructor
  · rintro ⟨r,p,pos,last⟩
    have zero (i : Nat) (h : r i = 0) : r (i+1) = 0 ∧ w i = false := by
      have s := p.2.2 i
      cases e : w i <;> simp [e,h] at s ⊢ <;> omega
    have after (i : Nat) (h : k < i) : r i = 0 := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases b : i = k
        · subst i; exact last
        exact (zero i (ih (by omega))).1
    have before (i : Nat) (h : i ≤ k) : 0 < r i := by
      apply Classical.byContradiction
      intro h0
      have a (j : Nat) : r (i+j) = 0 := by
        induction j with
        | zero => simp; omega
        | succ j ih => exact (zero _ ih).1
      have b := a (k-i)
      rw [Nat.add_sub_of_le h] at b
      omega
    have pair (i : Nat) (h : i ≤ k) : r i + rumorSeq 2 m 2 i = i+m+2 := by
      induction i with
      | zero => simp [p.1,rumorSeq]
      | succ i ih =>
        have a := ih (by omega)
        have b := before _ h
        have c := live _ h
        have d := p.2.1 (i+1)
        have e : rumorSeq 2 m 2 (i+1) < i+1+m := by rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
        have f := p.2.2 i
        have l := g.2.2 i
        split at f <;> split at l <;> omega
    have a := pair k (by omega)
    have b := p.2.2 k
    have c := g.2.2 k
    have d := bound m 2 hm (k+1)
    have endbits : w k = true ∧ carry m 2 k = true ∧ rumorSeq 2 m 2 (k+1) = 2 := by
      cases hw : w k <;> cases hq : carry m 2 k <;> simp [hw,hq] at b c ⊢ <;> omega
    refine ⟨endbits.2.1,endbits.2.2,?_⟩
    funext i
    unfold cut
    split
    · next h =>
        have u := pair i (by omega)
        have v := pair (i+1) h
        have f := p.2.2 i
        have l := g.2.2 i
        cases hw : w i <;> cases hc : carry m 2 i <;> simp [hw,hc] at f l ⊢ <;> omega
    · by_cases e : i = k
      · subst i; simp [endbits.1]
      simp [e,(zero i (after i (by omega))).2]
  · rintro ⟨hc,hz,rfl⟩
    let r := fun i => if i ≤ k then i+m+2-rumorSeq 2 m 2 i else 0
    refine ⟨r,⟨by simp [r,rumorSeq],?_,?_⟩,?_,by simp [r,show ¬ k+1 ≤ k by omega]⟩
    · intro i; unfold r; split <;> omega
    · intro i
      have a := bound m 2 hm i
      have b := bound m 2 hm (i+1)
      have c := g.2.2 i
      by_cases h : i < k
      · simp only [r,cut,if_pos h,if_pos (Nat.le_of_lt h),if_pos (show i+1 ≤ k from h)]
        cases e : carry m 2 i <;> simp [e] at c ⊢ <;> omega
      by_cases e : i = k
      · subst i; simp [r,cut,hc,hz,show ¬ k+1 ≤ k by omega] at c ⊢; omega
      simp [r,cut,h,e,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega]
    · have := bound m 2 hm k
      simp [r]; omega

theorem unit_shift (n i : Nat) (hn : 2 ≤ n) :
    rumorSeq 2 n 1 (i+1) = rumorSeq 2 (n+1) 2 i := by
  induction i with
  | zero => simp [rumorSeq,Nat.mod_eq_of_lt (show 2 < 1+n by omega)]
  | succ i ih => rw [rumorSeq,ih,rumorSeq,show i+1+1+n = i+1+(n+1) by omega]
end Weighted
#print axioms Weighted.dates
#print axioms Weighted.unit_shift
