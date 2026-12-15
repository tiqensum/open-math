import Criterion
namespace Positive

def flip (w : Nat → Bool) (i : Nat) := !(w i)

def Split (n k : Nat) : Prop :=
  ∃ w, weighted n w k = weighted n (flip w) k

theorem total (n k : Nat) (w : Nat → Bool) :
    weighted n w k + weighted n (flip w) k + (k+n+2) = 2^k*(n+2) := by
  induction k with
  | zero => simp [weighted]
  | succ k ih =>
    rw [weighted,weighted,Nat.pow_succ',Nat.mul_assoc,← ih]
    cases e : w k <;> simp [flip,e] <;> omega

-- No infinite extension of the candidate finite partition is assumed.
theorem finiteTrack (n x : Nat) (sm : 0 < x ∧ x ≤ n+1)
    (w : Nat → Bool) (k a : Nat) (ha : 0 < a ∧ a < k+n+2)
    (e : weighted n w k + a = 2^k*x) :
    a = r n x k ∨ a + r n x k = k+n+2 := by
  induction k generalizing a with
  | zero =>
    left
    simpa [weighted,r] using e
  | succ k ih =>
    rw [weighted,Nat.pow_succ',Nat.mul_assoc] at e
    let b := 2^k*x - weighted n w k
    have h : b = r n x k ∨ b + r n x k = k+n+2 := by
      apply ih <;> unfold b <;> split at e <;> omega
    have link : weighted n w k + b = 2^k*x := by unfold b; split at e <;> omega
    have g := (greedy n x sm).2.2 k
    have s := sharp n x sm k
    have p := bound n x sm (k+1)
    split at e <;> split at g <;> omega

theorem midpoint (n x k : Nat) (_sm : 0 < x ∧ x ≤ n+1) :
    r n x (k+1) = 1 ↔ 2*r n x k = k+n+2 := by
  rw [r]; split <;> omega

theorem split_iff (n x k : Nat) (center : 2*x = n+2) :
    Split n k ↔ r n x (k+1) = 1 := by
  have sm : 0 < x ∧ x ≤ n+1 := by omega
  rw [midpoint n x k sm]
  have tot (w : Nat → Bool) := total n k w
  have scale : 2^k*(n+2) = 2*(2^k*x) := by rw [← center,Nat.mul_left_comm]
  constructor
  · rintro ⟨w,h⟩
    have u := tot w
    rw [scale] at u
    have tr := finiteTrack n x sm w k (2^k*x - weighted n w k) (by omega) (by omega)
    omega
  · intro h
    refine ⟨carry n x,?_⟩
    have u := tot (carry n x)
    rw [scale] at u
    have t := telescope (greedy n x sm) k
    omega

theorem one_iff : ManyInfinite 0 1 ↔ ∀ D, ∃ k, D < k ∧ Split 0 k := by
  rw [criterionInfinite 0 1 (by decide)]
  constructor
  · intro h D
    obtain ⟨i,hi,e⟩ := h (D+1)
    cases i with
    | zero => omega
    | succ k => exact ⟨k,by omega,(split_iff 0 1 k rfl).mpr e⟩
  · intro h D
    obtain ⟨k,hk,e⟩ := h D
    exact ⟨k+1,by omega,(split_iff 0 1 k rfl).mp e⟩

-- Cancellation. From a known balanced prefix, test only the new block.
theorem cancel (n k l x : Nat) (center : 2*x=n+2) (first : Split n k) :
    Split n (k+l) ↔ Split (k+n) l := by
  have sm : 0 < x ∧ x ≤ n+1 := by omega
  have a := (midpoint n x k sm).mp ((split_iff _ _ _ center).mp first)
  rw [split_iff n x _ center,split_iff (k+n) (r n x k) _ a]
  have t := merge (n:=n) (m:=k+n) (x:=x) (y:=r n x k) (i:=k) (j:=0) (by omega) rfl (l+1)
  simpa using congrArg (fun v => v=1) t
end Positive
#print axioms Positive.one_iff
#print axioms Positive.cancel

namespace Positive

theorem cost (a t : Nat) (ha : 0 < a) :
    r a 1 t = 2^t ∨ r a 1 t + (a+t) ≤ 2^t := by
  induction t with
  | zero => simp [r]
  | succ t ih =>
    rw [r,Nat.pow_succ']
    split <;> omega

theorem gap (a t : Nat) (ha : 0 < a) (h : r 0 1 a = 1) :
    r 0 1 (a+t+1) = 1 →
    2^(t+1) = a+t+2 ∨ 3*(a+t)+2 ≤ 2^(t+1) := by
  intro e
  have p := (midpoint 0 1 (a+t) (by decide)).mp e
  have l := merge (n:=0) (m:=a) (x:=1) (y:=1) (i:=a) (j:=0) (by omega) h t
  rw [Nat.zero_add] at l
  rw [Nat.pow_succ']
  have c := cost a t ha
  omega

theorem sharpGap (a t : Nat) (h : r 0 1 a = 1) (e : 2^(t+1) = a+t+2) :
    r 0 1 (a+t+1) = 1 := by
  have l := merge (n:=0) (m:=a) (x:=1) (y:=1) (i:=a) (j:=0) (by omega) h t
  rw [Nat.zero_add] at l
  have w (j : Nat) : weighted a (fun _ => false) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [weighted,ih]
  rw [Nat.pow_succ'] at e
  have u := finiteTrack a 1 (by omega) (fun _ => false) t (2^t) (by omega)
    (by simp [w])
  apply (midpoint 0 1 _ (by decide)).mpr
  omega

-- If a return is the final one, its tail gives an explicit arithmetic obstruction.
theorem last_iff : ¬ManyInfinite 0 1 ↔
    ∃ a, 0 < a ∧ r 0 1 a = 1 ∧ ∀ t, 2*r a 1 t ≠ a+t+2 := by
  rw [criterionInfinite 0 1 (by decide)]
  constructor
  · intro h
    obtain ⟨D,e⟩ := Classical.not_forall.mp h
    have one : r 0 1 1 = 1 := by decide
    have aux (d : Nat) (p : 1 ≤ d) :
        ∃ a, 0 < a ∧ r 0 1 a = 1 ∧ ∀ i, a < i → i ≤ d → r 0 1 i ≠ 1 := by
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hit : r 0 1 (d+1) = 1
        · exact ⟨d+1,by omega,hit,by intros; omega⟩
        have hd : 1 ≤ d := by
          by_cases z : d = 0
          · subst d; contradiction
          omega
        obtain ⟨a,b,c,f⟩ := ih hd
        refine ⟨a,b,c,fun i hi le => ?_⟩
        by_cases u : i=d+1
        · rwa [u]
        exact f i hi (by omega)
    obtain ⟨a,b,c,f⟩ := aux (D+1) (by omega)
    refine ⟨a,b,c,fun t bad => ?_⟩
    have l := merge (n:=0) (m:=a) (x:=1) (y:=1) (i:=a) (j:=0) (by omega) c t
    rw [Nat.zero_add] at l
    have hit := (midpoint 0 1 (a+t) (by decide)).mpr (by omega)
    by_cases u : D < a+t+1
    · exact e ⟨_,u,hit⟩
    exact f _ (by omega) (by omega) hit
  · rintro ⟨a,_,c,f⟩ often
    obtain ⟨i,hi,u⟩ := often a
    let t := i-a-1
    have l := merge (n:=0) (m:=a) (x:=1) (y:=1) (i:=a) (j:=0) (by omega) c t
    rw [Nat.zero_add] at l
    rw [show i=a+t+1 by unfold t; omega] at u
    have hit := (midpoint 0 1 (a+t) (by decide)).mp u
    exact f t (by omega)
end Positive
#print axioms Positive.gap
#print axioms Positive.sharpGap
#print axioms Positive.last_iff
