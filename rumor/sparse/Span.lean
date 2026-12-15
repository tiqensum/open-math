import Spacing
import Twins
namespace Positive

theorem midTail {n k b : Nat} {s w} (p : Path n n w s) (pos : ∀ j, j ≤ k → 0 < s j)
    (last : s (k+1) = 0) (le : b ≤ k) (mid : 2*s b = b+n+2) :
    n ≤ 2^(k-b) := by
  have f : 2*s k = k+1+n := by
    have := pos k (by omega)
    have h := p.2.2 k
    split at h <;> omega
  have g (i : Nat) : s (b+1+i) ≤ 2^i ∨ b+1+i+n+2 ≤ s (b+1+i)+2^i := by
    induction i with
    | zero =>
      have h := p.2.2 b
      rw [Nat.pow_zero,Nat.add_zero]
      split at h <;> omega
    | succ i ih =>
      rw [Nat.pow_succ']
      have h := p.2.2 (b+1+i)
      change s (b+1+i+1) ≤ 2*2^i ∨ b+1+i+1+n+2 ≤ s (b+1+i+1) + 2*2^i
      split at h <;> omega
  have a := g (k-(b+1))
  rw [show b+1+(k-(b+1))=k by omega] at a
  rw [show k-b = k-(b+1)+1 by omega,Nat.pow_succ']
  omega

theorem spanCore {n k a b : Nat} {s w} (hn : 2 ≤ n) (p : Path n n w s)
    (pos : ∀ j, j ≤ k → 0 < s j) (last : s (k+1) = 0) (ab : a < b) (le : b ≤ k)
    (A : 2*s a = a+n+2) (B : 2*s b = b+n+2) :
    n^4 < (b+2)*2^(k+2) := by
  have ret (i : Nat) (mid : 2*s i = i+n+2) : r (n-1) 1 (i+2) = 1 := by
    have tr := tracks (by omega) p i
    have t : 2*r n n i = i+n+2 := by omega
    have q : r n n (i+1) = 1 := by rw [r]; split <;> omega
    have same := (meet_iff n n 2 i rfl).mpr ⟨i,by omega,q⟩
    have z : r (n-1) 1 1 = 2 := by rw [r,r]; split <;> omega
    have link := merge (n:=n-1) (x:=1) (i:=1) (m:=n) (y:=2) (j:=0) (by omega) z i
    rw [Nat.zero_add,Nat.add_comm 1,← same] at link
    rw [r,link]; split <;> omega
  have sm : 0 < 1 ∧ 1 ≤ n-1+1 := by omega
  have aa : r (n-1) 1 (0+(a+2)) = 1 := by rw [Nat.zero_add]; exact ret a A
  have bb : r (n-1) 1 (0+(a+2)+(b-a)) = 1 := by rw [show 0+(a+2)+(b-a)=b+2 by omega]; exact ret b B
  let l := max (a+2) (b-a)
  let m := min (a+2) (b-a)
  have u := spacing (n-1) 1 0 (a+2) (b-a) l sm rfl aa bb (by omega) (by omega) (by unfold l; omega) (by unfold l; omega)
  rw [show a+2+(b-a)=b+2 by omega] at u
  have v : n*n < (b+2)*2^l := Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) u
  have g (i d : Nat) (x : r (n-1) 1 i = 1) (y : r (n-1) 1 (i+d) = 1) (pd : 0 < d) :
      n ≤ 2^d := by
    obtain ⟨j,hj,e⟩ := grid _ _ _ _ d sm x y pd (by omega)
    have z : 1 ≤ j := by
      by_cases zz : j=0
      · rw [zz,Nat.mul_zero] at e; have := Nat.two_pow_pos d; omega
      omega
    have := Nat.mul_le_mul_left (n-1+i+1) z
    omega
  have h : n ≤ 2^m := by
    unfold m
    rcases Nat.le_total (a+2) (b-a) with e|e
    · rw [Nat.min_eq_left e]; exact g 0 (a+2) rfl aa (by omega)
    · rw [Nat.min_eq_right e]; exact g _ _ aa bb (by omega)
  have y := Nat.mul_lt_mul_of_pos_right v (show 0 < n*n by exact Nat.mul_pos (by omega) (by omega))
  have z := Nat.mul_le_mul_left ((b+2)*2^l) (Nat.mul_le_mul h (midTail p pos last le B))
  have out := Nat.lt_of_lt_of_le y z
  rw [Nat.mul_assoc (b+2),← Nat.pow_add,← Nat.pow_add,show l+(m+(k-b))=k+2 by unfold m l; omega] at out
  rw [show n^4 = n*n*(n*n) by rw [show 4=2+2 by rfl,Nat.pow_add,Nat.pow_two]]
  exact out
end Positive
#print axioms Positive.spanCore

namespace Positive
-- Keep the final exponent k fixed while following the argument of twinCross.
theorem twinSpan {n k : Nat} {u v : Nat → Bool} (hn : 2 ≤ n)
    (hu : EndsAt n k u) (hv : EndsAt n k v) (d : u ≠ v) :
    n^4 < (k+2)*2^(k+2) := by
  obtain ⟨s,p,ps,es⟩ := hu
  obtain ⟨t,q,pt,et⟩ := hv
  have some : ∃ i, i ≤ k ∧ s i ≠ t i := by
    apply Classical.byContradiction
    intro bad
    have same (i : Nat) : s i = t i := by
      induction i with
      | zero => rw [p.1,q.1]
      | succ i ih =>
        by_cases le : i+1 ≤ k
        · exact Classical.byContradiction fun h => bad ⟨_,le,h⟩
        by_cases eq : i = k
        · subst i; rw [es,et]
        have zs (a : Nat) : s (k+1+a) = 0 := by
          induction a with
          | zero => exact es
          | succ a ia =>
            change s (k+1+a+1) = 0
            have := p.2.2 (k+1+a); split at this <;> omega
        have z := zs (i-(k+1))
        rw [Nat.add_sub_of_le (by omega)] at z
        have x := p.2.2 i
        have y := q.2.2 i
        split at x <;> split at y <;> omega
    apply d
    funext i
    have a := p.2.2 i
    have b := q.2.2 i
    have c := same i
    have f := same (i+1)
    cases e : u i <;> cases g : v i <;> simp [e,g] at a b ⊢ <;> omega
  have comp (i : Nat) (l : i ≤ k) (ne : s i ≠ t i) : s i+t i = i+n+2 := by
    have A := tracks (by omega) p i
    have B := tracks (by omega) q i
    have a := strictTo p es i (by omega)
    have b := strictTo q et i (by omega)
    have c := ps i l
    have f := pt i l
    have z := bound n n (by omega) i
    omega
  obtain ⟨i,l,ne⟩ := some
  have first (j : Nat) (le : j ≤ k) (diff : s j ≠ t j) :
      ∃ a, a < j ∧ 2*s a = a+n+2 := by
    induction j with
    | zero => rw [p.1,q.1] at diff; contradiction
    | succ j ih =>
      by_cases eq : s j = t j
      · have a := p.2.2 j
        have b := q.2.2 j
        have c := comp (j+1) le diff
        exact ⟨j,by omega,by split at a <;> split at b <;> omega⟩
      obtain ⟨a,b,c⟩ := ih (by omega) eq
      exact ⟨a,by omega,c⟩
  have last (h : Nat) (le : i+h ≤ k+1) (eq : s (i+h) = t (i+h)) :
      ∃ b, i < b ∧ b ≤ k ∧ 2*s b = b+n+2 := by
    induction h with
    | zero => contradiction
    | succ h ih =>
      by_cases E : s (i+h) = t (i+h)
      · exact ih (by omega) E
      have c := comp (i+h) (by omega) E
      have a := p.2.2 (i+h)
      have b := q.2.2 (i+h)
      change s (i+h+1) = t (i+h+1) at eq
      have mid : 2*s (i+h+1) = i+h+1+n+2 := by split at a <;> split at b <;> omega
      have lt : i+h+1 ≤ k := by
        by_cases X : i+h+1=k+1
        · rw [X,es] at mid; omega
        omega
      exact ⟨i+h+1,by omega,lt,mid⟩
  obtain ⟨a,al,A⟩ := first i l ne
  obtain ⟨b,bl,bb,B⟩ := last (k+1-i) (by omega) (by rw [Nat.add_sub_of_le (by omega),es,et])
  exact Nat.lt_of_lt_of_le (spanCore hn p ps es (show a < b by omega) bb A B)
    (Nat.mul_le_mul_right _ (by omega))
end Positive
#print axioms Positive.twinSpan
