import Criterion

namespace Positive
-- Any interior endpoint determines the initial state up to reflection
-- under the positive dynamics. Congruences allow the initial state to vary.
theorem endpoint (n x : Nat) (w : Nat → Bool) (k v : Nat)
    (hv : 0 < v ∧ v ≤ k+n+1) (e : weighted n w k + v = 2^k*x) :
    (0 < x ∧ x ≤ n+1) ∧ (v = r n x k ∨ (0 < k ∧ v + r n x k = k+n+2)) := by
  induction k generalizing v with
  | zero =>
    simp [weighted] at e
    simp [r]; omega
  | succ k ih =>
    rw [weighted,Nat.pow_succ',Nat.mul_assoc] at e
    let u := 2^k*x - weighted n w k
    have a : 0 < u ∧ u ≤ k+n+1 := by unfold u; split at e <;> omega
    have h : weighted n w k + u = 2^k*x := by unfold u; omega
    obtain ⟨small,prior⟩ := ih u a h
    refine ⟨small,?_⟩
    have step := (greedy n x small).2.2 k
    have b := bound n x small k
    have c := sharp n x small k
    have d := bound n x small (k+1)
    split at e <;> split at step <;> omega

def sieve (n L : Nat) := ∃ w, 2^L ∣ weighted n w L + 1

theorem sieve_iff (n L : Nat) :
    sieve n L ↔ ∃ x, (0 < x ∧ x ≤ n+1) ∧ r n x L = 1 := by
  constructor
  · rintro ⟨w,x,e⟩
    obtain ⟨small,h⟩ := endpoint n x w L 1 (by omega) e
    refine ⟨x,small,?_⟩
    cases L with
    | zero => simp [r,weighted] at e ⊢; omega
    | succ k => have := sharp n x small k; omega
  · rintro ⟨x,small,e⟩
    refine ⟨carry n x,x,?_⟩
    simpa only [e] using telescope (greedy n x small) L

theorem target (M : Nat) : sieve 0 M ↔ r 0 1 M = 1 := by
  rw [sieve_iff]
  constructor
  · rintro ⟨x,b,h⟩
    rwa [show x=1 by omega] at h
  · exact fun h => ⟨1,by decide,h⟩

theorem exactSieve : ManyInfinite 0 1 ↔ ∀ D, ∃ M, D < M ∧ sieve 0 M := by
  rw [criterionInfinite 0 1 (by decide)]
  simp only [target]

theorem suffix (n L : Nat) (h : r 0 1 (L+n) = 1) : sieve n L := by
  refine (sieve_iff n L).mpr ⟨r 0 1 n,?_,?_⟩
  · simpa using bound 0 1 (by decide) n
  · have a := merge (n:=0) (x:=1) (m:=n) (y:=r 0 1 n) (i:=n) (j:=0) (by omega) rfl L
    rw [Nat.zero_add,Nat.add_comm n L,h] at a
    exact a.symm

end Positive
#print axioms Positive.exactSieve
#print axioms Positive.suffix
