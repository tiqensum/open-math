import Endpoints

namespace Positive

def Cross (n : Nat) :=
  ∃ k w s, Path n n w s ∧ (∀ j, j ≤ k → 0 < s j) ∧ s (k+1) = 0 ∧
  ∃ a b, a < b ∧ b ≤ k ∧ 2*s a = a+n+2 ∧ 2*s b = b+n+2

def Twice (n : Nat) :=
  ∃ a b, a < b ∧ r n n (a+1) = 1 ∧ r n n (b+1) = 1

theorem strictTo {n k : Nat} {s w} (p : Path n n w s) (h : s k = 0)
    (j : Nat) (le : j ≤ k) : s j < j+n+2 := by
  apply Classical.byContradiction
  intro bad
  have grow (t : Nat) : j+t+n+2 ≤ s (j+t) := by
    induction t with
    | zero => simp; omega
    | succ t ih =>
      have u := p.2.2 (j+t)
      change j+t+1+n+2 ≤ s (j+t+1)
      split at u <;> omega
  have a := grow (k-j)
  rw [Nat.add_sub_of_le le] at a
  omega

theorem twinCross {n : Nat} (hn : 2 ≤ n) (tw : Twin n) : Cross n := by
  obtain ⟨k,u,v,⟨s,p,ps,es⟩,⟨t,q,pt,et⟩,d⟩ := tw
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
  exact ⟨k,u,s,p,ps,es,a,b,by omega,bb,A,B⟩

theorem crossTwin {n : Nat} (c : Cross n) : Twin n := by
  obtain ⟨k,u,s,p,ps,es,a,b,lt,le,A,B⟩ := c
  let v := fun i => if a ≤ i ∧ i < b then !(u i) else u i
  let t := fun i => if a < i ∧ i < b then i+n+2-s i else s i
  have shift (i : Nat) (lo : a ≤ i) (hi : i ≤ b) : t i + s i = i+n+2 := by
    have z := p.2.1 i
    unfold t
    by_cases e : i=a
    · subst i; simp; omega
    by_cases f : i=b
    · subst i; simp; omega
    split <;> omega
  refine ⟨k,u,v,⟨s,p,ps,es⟩,⟨t,⟨by simp [t,p.1],?_,?_⟩,?_,?_⟩,?_⟩
  · intro i; have := p.2.1 i; unfold t; split <;> omega
  · intro i
    have q := p.2.2 i
    by_cases h : a ≤ i ∧ i < b
    · have r1 := shift i h.1 (by omega)
      have r2 := shift (i+1) (by omega) h.2
      cases e : u i <;> simp [v,h,e] at q ⊢ <;> omega
    simpa [v,t,h,show ¬(a < i ∧ i < b) by omega,
        show ¬(a < i+1 ∧ i+1 < b) by omega] using q
  · intro i il
    have z := strictTo p es i (by omega)
    have y := ps i il
    unfold t; split <;> omega
  · simp [t,show ¬k+1 < b by omega,es]
  · intro e
    have := congrFun e a
    cases h : u a <;> simp [v,h,lt] at this

theorem twin_iff_cross (n : Nat) (hn : 2 ≤ n) : Twin n ↔ Cross n :=
  ⟨twinCross hn,crossTwin⟩

theorem twinTwice {n : Nat} (hn : 2 ≤ n) (tw : Twin n) : Twice n := by
  obtain ⟨k,w,s,p,_,_,a,b,ab,_,A,B⟩ := twinCross hn tw
  have ret (i : Nat) (mid : 2*s i = i+n+2) : r n n (i+1) = 1 := by
    have z := tracks (by omega) p i
    have h := bound n n (by omega) i
    rw [r]; split <;> omega
  exact ⟨a,b,ab,ret a A,ret b B⟩

theorem twiceTwin {n : Nat} (hn : 2 ≤ n) (all : AllDiag) (tw : Twice n) : Twin n := by
  obtain ⟨a,b,ab,A,B⟩ := tw
  have sm : 0 < n ∧ n ≤ n+1 := by omega
  have mid (j : Nat) (e : r n n (j+1) = 1) : 2*r n n j = j+n+2 := by
    rw [r] at e; split at e <;> omega
  let M := b+2+n
  obtain ⟨v,t,q,k,h⟩ := all M (by unfold M; omega)
  have early (k : Nat) (h : t k = 0) : ∃ j, t (j+1) = 0 ∧ ∀ i, i ≤ j → 0 < t i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => rw [q.1] at h; unfold M at h; omega
      | succ k =>
        by_cases e : ∃ i, i ≤ k ∧ t i = 0
        · obtain ⟨i,l,z⟩ := e
          exact ih i (by omega) z
        exact ⟨k,h,fun i l => Nat.pos_of_ne_zero fun bad => e ⟨i,l,bad⟩⟩
  obtain ⟨j,z,f⟩ := early k h
  let u := fun i => if i < b then carry n n i else
    if i=b then false else if i=b+1 then true else v (i-(b+2))
  let s := fun i => if i ≤ b then r n n i else if i=b+1 then M else t (i-(b+2))
  have init (i : Nat) (le : i ≤ b) : s i = r n n i := by simp [s,le]
  have step : s (b+1) = M := by simp [s,show ¬b+1 ≤ b by omega]
  have tail (i : Nat) (le : b+2 ≤ i) : s i = t (i-(b+2)) := by
    simp [s,show ¬i ≤ b by omega,show i ≠ b+1 by omega]
  have mt : s (b+2) = M := by rw [tail _ (by omega),Nat.sub_self,q.1]
  apply crossTwin
  refine ⟨b+2+j,u,s,⟨by rw [init _ (by omega)]; rfl,?_,?_⟩,?_,?_,a,b,ab,by omega,?_,?_⟩
  · intro i
    by_cases le : i ≤ b
    · rw [init i le]; have := bound n n sm i; omega
    by_cases e : i=b+1
    · subst i; rw [step]; unfold M; omega
    rw [tail i (by omega)]
    have := q.2.1 (i-(b+2))
    unfold M at this; omega
  · intro i
    by_cases lt : i < b
    · rw [init i (by omega),init _ (by omega)]
      simpa [u,lt] using (greedy n n sm).2.2 i
    by_cases eq : i=b
    · subst i; rw [step,init _ (by omega)]
      simp [u,M]; have := mid b B; omega
    by_cases eq2 : i=b+1
    · subst i; rw [mt,step]
      simp [u,M,show b+1 ≠ b by omega,lt]; omega
    rw [tail _ (by omega),tail _ (by omega),show i+1-(b+2)=i-(b+2)+1 by omega]
    have g := q.2.2 (i-(b+2))
    rw [show i-(b+2)+1+M=i+1+n by unfold M; omega] at g
    simpa [u,lt,eq,eq2] using g
  · intro i il
    by_cases e : i ≤ b
    · rw [init i e]; exact (bound n n sm i).1
    by_cases eq : i=b+1
    · subst i; rw [step]; unfold M; omega
    rw [tail _ (by omega)]
    exact f _ (by omega)
  · rw [tail _ (by omega),show b+2+j+1-(b+2)=j+1 by omega,z]
  · rw [init _ (by omega)]; exact mid a A
  · rw [init _ (by omega)]; exact mid b B

theorem twin_iff_twice (n : Nat) (hn : 2 ≤ n) (all : AllDiag) : Twin n ↔ Twice n :=
  ⟨twinTwice hn,twiceTwin hn all⟩
end Positive
#print axioms Positive.twin_iff_cross
#print axioms Positive.twin_iff_twice
