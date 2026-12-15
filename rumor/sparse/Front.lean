import Endpoints
import Packing
import Link
namespace Positive

-- For restart index m, look back half the absolute index preceding m.
def candidate (m : Nat) := Sparse.admitted ((m-1)/2) (m-1)

theorem half (tw : ∀ m, 4 ≤ m → candidate m → Twin m) : ManyInfinite 0 1 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,a,h,_,q⟩ := afterLast no
  have c : candidate (L+1) := by
    have e := suffix (L-L/2) (L/2) (by rwa [show L/2+(L-L/2)=L by omega])
    rw [Sparse.sieve_link,show L-L/2+L/2=L by omega] at e
    exact e
  obtain ⟨i,b⟩ := nextTwin (by omega) (tw (L+1) (by omega) c)
  exact q i b

-- Bound any distinct candidates in a block of width 2^L from 2L+1 onward.
theorem blocks (h L N start : Nat) (long : 2^(Sparse.d h+1)+Sparse.d h ≤ L)
    (late : 2*L < start) (m : Nat → Nat)
    (inside : ∀ i, i<N → start ≤ m i ∧ m i < start+2^L)
    (distinct : ∀ i j, i<N → j<N → m i=m j → i=j)
    (ok : ∀ i, i<N → candidate (m i)) : N*2^h ≤ 2^(L-1) := by
  have p := Nat.two_pow_pos L
  apply Sparse.density h L N long (fun i => (m i-1)%2^L) (fun _ _ => Nat.mod_lt _ p)
  · intro i j a b e
    have u := inside i a
    have v := inside j b
    have x := Nat.mod_add_div (m i-1) (2^L)
    have y := Nat.mod_add_div (m j-1) (2^L)
    apply distinct i j a b
    by_cases l : (m i-1)/2^L = (m j-1)/2^L
    · rw [l] at x; omega
    by_cases z : (m i-1)/2^L < (m j-1)/2^L
    · have d := Nat.mul_le_mul_left (2^L) z
      rw [Nat.mul_succ] at d; omega
    have d := Nat.mul_le_mul_left (2^L) (show (m j-1)/2^L+1 ≤ (m i-1)/2^L by omega)
    rw [Nat.mul_succ] at d; omega
  · intro i a
    have u := inside i a
    obtain ⟨w,v⟩ := ok i a
    have t := Sparse.truncateV v (show L ≤ (m i-1)/2 by omega)
    refine ⟨w,?_⟩
    unfold Sparse.Valid at *
    rwa [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]

-- Sharp first return of a positive path starting at m = 2^u-u.
theorem fast {u m : Nat} (size : m+u=2^u) (hm : 4 ≤ m) (hu : 2 ≤ u) :
    (∀ i, i+1 < u → r m 2 i = 2^(i+1)) ∧ r m 2 (u-1) = 1 := by
  have exp (i : Nat) (h : i+1 < u) : 2^(i+1) ≤ m+i := by
    have a (t : Nat) : 2^(i+1)+t ≤ 2^(i+1+t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have z := Nat.two_pow_pos (i+1+t)
        have e : 2^(i+1+(t+1)) = 2*2^(i+1+t) := Nat.pow_succ'
        omega
    have y := a (u-(i+2))
    have l := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤i+1 by omega)
    have step := Nat.pow_le_pow_right (show 0<2 by decide) (show i+1+(u-(i+2))+1 ≤ u by omega)
    rw [Nat.pow_succ'] at step
    omega
  have run (i : Nat) (h : i+1 < u) : r m 2 i = 2^(i+1) := by
    induction i with
    | zero => simp [r]
    | succ i ih =>
      have a := exp _ h
      rw [Nat.pow_succ'] at a
      rw [r,ih (by omega),Nat.pow_succ']; split <;> omega
  refine ⟨run,?_⟩
  rw [show u-1=u-2+1 by omega,r,run _ (by omega)]
  have e : 2*2^(u-2+1)=2^u := by rw [← Nat.pow_succ',show (u-2+1).succ=u by omega]
  split <;> omega

theorem sameClass {u c : Nat} (hu : 20 ≤ u) (hc : c<2^20) (cong : (u+c)%2^20=0) :
    (2^u-u)%2^20=c := by
  have e := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hu)
  have l : u < 2^u := Nat.lt_two_pow_self
  omega

end Positive
#print axioms Positive.half
#print axioms Positive.blocks
#print axioms Positive.fast
#print axioms Positive.sameClass
