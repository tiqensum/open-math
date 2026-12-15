import Criterion
import Inverse

namespace Positive
open OMA.S_oeis_a177356

def FinitePath (n x : Nat) := ∃ w s, Path n x w s ∧ ∃ t, s t = 0
def Quiet (n x : Nat) := ∀ j, r n x (j+1) ≠ 1
def High (n x : Nat) := ∃ j, 0 < j ∧ r n x j = j+n
def AllDiag := ∀ m, 2 ≤ m → FinitePath m m

theorem quietFinite {n x : Nat} (aa : 0 < x ∧ x ≤ n) (q : Quiet n x) :
    FinitePath n x ↔ High n x := by
  have a : 0 < x ∧ x ≤ n+1 := by omega
  constructor
  · rintro ⟨w,s,p,t,h⟩
    apply Classical.byContradiction
    intro miss
    have track (i : Nat) : s i = r n x i ∨ s i = i+n+2 := by
      induction i with
      | zero => exact Or.inl p.1
      | succ i ih =>
        have z : r n x (i+1) ≠ i+1+n := fun e => miss ⟨i+1, by omega,e⟩
        have b := sharp n x a i
        have c := bound n x a (i+1)
        have d := q i
        have u := p.2.2 i
        have v := p.2.1 (i+1)
        have g := (greedy n x a).2.2 i
        split at u <;> split at g <;> omega
    have := track t
    have := bound n x a t
    omega
  · rintro ⟨_ | k,h,e⟩
    · omega
    let w := fun i => if i < k then carry n x i else decide (i = k)
    let s := fun i => if i ≤ k then r n x i else 0
    refine ⟨w,s,⟨by simp [s,r],?_,?_⟩,k+1,by simp [s,show ¬k+1 ≤ k by omega]⟩
    · intro i; have := bound n x a i; unfold s; split <;> omega
    · intro i
      by_cases lt : i < k
      · simpa [w,s,lt,show i+1 ≤ k from lt,show i ≤ k by omega] using (greedy n x a).2.2 i
      by_cases eq : i=k
      · subst i
        have b : r n x k ≤ k+n := by
          cases k with
          | zero => simpa [r] using aa.2
          | succ i => exact sharp n x a i
        rw [r] at e
        simp [w,s,show ¬k+1 ≤ k by omega]
        split at e <;> omega
      simp [w,s,lt,eq,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega]

theorem restart (n x d t : Nat) :
    r (d+n) (r n x d) t = r n x (d+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ d t]
    simp only [r, ih,show t+1+(d+n)=d+t+1+n by omega]

theorem persist {n x : Nat} (n2 : 2 ≤ n) (q : Quiet n x) (all : AllDiag)
    (one : High n x) : ∀ D, ∃ j, D < j ∧ r n x j = j+n := by
  intro D
  induction D with
  | zero => exact one
  | succ D ih =>
    obtain ⟨k,lt,h⟩ := ih
    have silent : Quiet (k+n) (k+n) := by
      intro i
      have b := restart n x k (i+1)
      rw [h] at b
      rw [b]; exact q (k+i)
    obtain ⟨j,hj,e⟩ := (quietFinite (by omega) silent).mp (all (k+n) (by omega))
    refine ⟨k+j,by omega,?_⟩
    rw [← restart,h,e]; omega

theorem highOrLive {n x : Nat} (a : 0 < x ∧ x ≤ n) (miss : ¬High n x) :
    ∀ i, rumorSeq 2 n x i ≠ 0 := by
  have eq (i : Nat) : rumorSeq 2 n x i = r n x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have b : r n x i ≤ i+n := by
        cases i with
        | zero => simpa [r] using a.2
        | succ k => exact sharp n x (by omega) k
      have z : r n x (i+1) ≠ i+1+n := fun e => miss ⟨i+1,by omega,e⟩
      rw [rumorSeq,ih,r]; rw [r] at z
      split
      · next h => rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      · next h =>
          rw [if_neg h] at z
          rw [Nat.mod_eq_of_lt (by omega)]
  intro i
  rw [eq]
  have := bound n x (by omega) i
  omega

theorem endpoints {n : Nat} (a : 2 ≤ n) (q : Quiet n 2) (all : AllDiag) :
    (∀ D, ∃ j, D < j ∧ r n 2 j = 2) ∧
    ((∀ D, ∃ j, D < j ∧ r n 2 j = j+n) ∨
      (¬FinitePath n 2 ∧ ∀ i, rumorSeq 2 n 2 i ≠ 0)) := by
  have s : 2+n=n+2 := by omega
  have apart (i : Nat) : r n 2 i ≠ r n n i := by
    intro e
    obtain ⟨j,_,f⟩ := (meet_iff n 2 n i s).mp e
    exact q j f
  have z : Quiet n n := by
    intro i h
    exact apart i (((meet_iff n n 2 i rfl).mpr ⟨i,by omega,h⟩).symm)
  constructor
  · intro D
    obtain ⟨j,lt,e⟩ := persist a z all ((quietFinite (by omega) z).mp (all n a)) D
    have := (mirror n 2 n j s).resolve_left (apart j)
    exact ⟨j,lt,by omega⟩
  · by_cases h : High n 2
    · exact Or.inl (persist a q all h)
    exact Or.inr ⟨fun f => h ((quietFinite (by omega) q).mp f),highOrLive (by omega) h⟩
end Positive
#print axioms Positive.endpoints

namespace Positive
open OMA.S_oeis_a177356

theorem afterLast (no : ¬ ManyInfinite 0 1) :
    ∃ L, 3 ≤ L ∧ r 0 1 L = 1 ∧ (∀ t, r 0 1 (L+1+t) = r (L+1) 2 t) ∧ Quiet (L+1) 2 := by
  obtain ⟨D,hD⟩ := Classical.not_forall.mp
    (fun h => no ((criterionInfinite 0 1 (by decide)).mpr h))
  have find (d : Nat) (h : ¬∃ i, d < i ∧ r 0 1 i = 1) :
      ∃ L, 3 ≤ L ∧ r 0 1 L = 1 ∧ ∀ i, L < i → r 0 1 i ≠ 1 := by
    have a : r 0 1 3 = 1 := by decide
    induction d with
    | zero => exact False.elim (h ⟨3,by decide,a⟩)
    | succ d ih =>
      by_cases b : r 0 1 (d+1) = 1
      · have : 3 ≤ d+1 := by
          apply Classical.byContradiction
          intro bad
          exact h ⟨3,by omega,a⟩
        exact ⟨d+1,this,b,fun i lt e => h ⟨i,lt,e⟩⟩
      apply ih
      rintro ⟨i,lt,e⟩
      by_cases eq : i=d+1
      · exact b (eq ▸ e)
      exact h ⟨i,by omega,e⟩
  obtain ⟨L,a,b,c⟩ := find D hD
  have f : r 0 1 (L+1) = 2 := by rw [r,b]; split <;> omega
  have g (t : Nat) : r 0 1 (L+1+t) = r (L+1) 2 t := by
    rw [← restart 0 1 (L+1) t, f]
  exact ⟨L,a,b,g,fun j => by rw [← g]; exact c _ (by omega)⟩

theorem both (no : ¬ ManyInfinite 0 1) (all : AllDiag)
    (stop : ∀ m, 4 ≤ m → ∃ i, rumorSeq 2 m 2 i = 0) :
    (∀ D, ∃ j, D < j ∧ r 0 1 j = 2) ∧ (∀ D, ∃ j, D < j ∧ r 0 1 j = j) := by
  obtain ⟨L,a,_,g,q⟩ := afterLast no
  obtain ⟨low,high⟩ := endpoints (by omega) q all
  constructor
  · intro D
    obtain ⟨j,lt,e⟩ := low D
    exact ⟨L+1+j,by omega,by rw [g,e]⟩
  · rcases high with h|h
    · intro D
      obtain ⟨j,lt,e⟩ := h D
      exact ⟨L+1+j,by omega,by rw [g,e]; omega⟩
    obtain ⟨i,hi⟩ := stop (L+1) (by omega)
    exact False.elim (h.2 i hi)
end Positive
#print axioms Positive.both

namespace Positive
-- k is the last selected bit. Require a positive residual through k.
def EndsAt (n k : Nat) (w : Nat → Bool) :=
  ∃ s, Path n n w s ∧ (∀ j, j ≤ k → 0 < s j) ∧ s (k+1) = 0

-- All finite decompositions take one common sequence of decisions
-- up to their last bit. The last bit alone reverses that decision.
def Rigid (n : Nat) :=
  ∀ k w, EndsAt n k w → ∀ i,
    w i = if i < k then carry n n i else decide (i = k)

theorem rigid_of_quiet {n : Nat} (hn : 2 ≤ n) (q : Quiet n n) : Rigid n := by
  intro k w e i
  obtain ⟨s,p,pos,stop⟩ := e
  have small : 0 < n ∧ n ≤ n+1 := by omega
  have strict (j : Nat) (le : j ≤ k+1) : s j < j+n+2 := by
    apply Classical.byContradiction
    intro bad
    have grow (t : Nat) : j+t+n+2 ≤ s (j+t) := by
      induction t with
      | zero => simp; omega
      | succ t ih =>
        have u := p.2.2 (j+t)
        change j+t+1+n+2 ≤ s (j+t+1)
        split at u <;> omega
    have a := grow (k+1-j)
    rw [Nat.add_sub_of_le le] at a
    omega
  have same (j : Nat) (le : j ≤ k) : s j = r n n j := by
    induction j with
    | zero => exact p.1
    | succ j ih =>
      have a := ih (by omega)
      have b := pos _ le
      have c := strict (j+1) (by omega)
      have d := q j
      have f := p.2.2 j
      have g := (greedy n n small).2.2 j
      have h := sharp n n small j
      have u := bound n n small (j+1)
      split at f <;> split at g <;> omega
  have f := p.2.2 i
  by_cases lt : i < k
  · rw [if_pos lt]
    have a := same i (by omega)
    have b := same (i+1) lt
    have g := (greedy n n small).2.2 i
    cases u : w i <;> cases v : carry n n i <;> simp [u,v] at f g ⊢ <;> omega
  rw [if_neg lt]
  by_cases eq : i = k
  · subst i
    have := pos k (by omega)
    cases u : w k <;> simp [u] at f ⊢ <;> omega
  have after (t : Nat) : s (k+1+t) = 0 := by
    induction t with
    | zero => exact stop
    | succ t ih => change s (k+1+t+1) = 0; have g := p.2.2 (k+1+t); split at g <;> omega
  have z := after (i-(k+1))
  rw [Nat.add_sub_of_le (by omega)] at z
  cases u : w i <;> simp [u,eq] at f ⊢ <;> omega

theorem obstruction (no : ¬ ManyInfinite 0 1) (all : AllDiag) :
    ∀ D, ∃ m, D < m ∧ 4 ≤ m ∧ Rigid m ∧ Quiet m m ∧ High m m := by
  obtain ⟨L,a,_,_,q⟩ := afterLast no
  have z : Quiet (L+1) (L+1) := by
    intro i h
    have e := (meet_iff (L+1) (L+1) 2 i rfl).mpr ⟨i,by omega,h⟩
    obtain ⟨j,_,u⟩ := (meet_iff (L+1) 2 (L+1) i (by omega)).mp e.symm
    exact q j u
  intro D
  obtain ⟨j,b,e⟩ := persist (by omega) z all
    ((quietFinite (by omega) z).mp (all _ (by omega))) D
  have silent : Quiet (j+(L+1)) (j+(L+1)) := by
    intro i h
    have t := restart (L+1) (L+1) j (i+1)
    rw [e] at t
    rw [t] at h
    exact z (j+i) h
  exact ⟨_,by omega,by omega,rigid_of_quiet (by omega) silent,silent,
    (quietFinite (by omega) silent).mp (all _ (by omega))⟩
end Positive
#print axioms Positive.obstruction

namespace Positive
-- "Two at one ending" is an entirely finite condition.
def Twin (m : Nat) := ∃ k u v, EndsAt m k u ∧ EndsAt m k v ∧ u ≠ v

theorem twinsSuffice (all : AllDiag) (tw : ∃ D, ∀ m, D < m → Twin m) :
    ManyInfinite 0 1 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨D,tw⟩ := tw
  obtain ⟨m,b,_,rig,_⟩ := obstruction no all D
  obtain ⟨k,u,v,p,q,diff⟩ := tw m b
  exact diff (funext fun i => (rig k u p i).trans (rig k v q i).symm)
end Positive
#print axioms Positive.twinsSuffice

namespace Positive
theorem cutHigh {n k : Nat} {s : Nat → Nat} {w : Nat → Bool}
    (p : Path n n w s) (live : ∀ i, 0 < s i) (endpt : s (k+1) = k+1+n)
    (interior : s k ≤ k+n) :
    EndsAt n k (fun i => if i < k then w i else decide (i=k)) := by
  have step := p.2.2 k
  split at step <;> try omega
  refine ⟨fun i => if i ≤ k then s i else 0,⟨by simp [p.1],?_,?_⟩,?_,by simp [show ¬k+1 ≤ k by omega]⟩
  · intro i; have := p.2.1 i; simp only; split <;> omega
  · intro i
    by_cases lt : i < k
    · simpa [lt,show i ≤ k by omega,show i+1 ≤ k by omega] using p.2.2 i
    by_cases eq : i = k
    · subst i; simp [show ¬ k+1 ≤ k by omega]; omega
    simp [eq,lt,show ¬ i ≤ k by omega,show ¬i+1 ≤ k by omega]
  · intro j le; simp [le,live]

theorem four {n a b c k : Nat} (hn : 2 ≤ n) (ab : a < b) (bc : b < c) (ck : c < k)
    (ra : r n n (a+1) = 1) (rb : r n n (b+1) = 1) (rc : r n n (c+1) = 1)
    (last : r n n (k+1) = k+1+n) :
    ∃ F : Bool → Bool → Nat → Bool, (∀ u v, EndsAt n k (F u v)) ∧
      (∀ u v u' v', F u v = F u' v' → u=u' ∧ v=v') := by
  have sm : 0 < n ∧ n ≤ n+1 := by omega
  let mask := fun (u v : Bool) (i : Nat) => if i=a+1 then u else if i=b+1 then v else false
  let F := fun (u v : Bool) (i : Nat) => if i<k then word n n (mask u v) i else decide (i=k)
  refine ⟨F,?_,?_⟩
  · intro u v
    have off (j : Nat) (h : c < j) : orient n n (mask u v) j = false := by
      induction j with
      | zero => omega
      | succ j ih =>
        rw [orient]; split
        · simp [mask,show j ≠ a by omega,show j ≠ b by omega]
        · by_cases e : j=c
          · subst j; contradiction
          exact ih (by omega)
    apply cutHigh (oriented n n sm (mask u v))
    · intro i
      have := bound n n sm i
      unfold value; split <;> omega
    · simp [value,off _ (show c < k+1 by omega),last]
    · simp only [value,off _ ck,Bool.false_eq_true,if_false]
      cases k with
      | zero => omega
      | succ j => exact sharp n n sm j
  · intro u v u' v' eq
    have h := congrFun eq a
    have g := congrFun eq b
    simp [F,word,orient,ra,rb,mask,show a<k by omega,show b<k by omega,
      show b ≠ a by omega] at h g
    constructor
    · cases u <;> cases u' <;> cases e : carry n n a <;> simp [e] at h ⊢
    · cases v <;> cases v' <;> cases e : carry n n b <;> simp [e] at g ⊢
end Positive
#print axioms Positive.four

namespace Positive
def FourAt (n M : Nat) :=
  ∃ k, k+1+n=M ∧ ∃ F : Bool → Bool → Nat → Bool, (∀ u v, EndsAt n k (F u v)) ∧
      (∀ u v u' v', F u v = F u' v' → u=u' ∧ v=v')

theorem through
    (layer : ∀ x, 0 < x → x ≤ 10000002 →
      r 10000001 x 292467993 = 151233998)
    (first : r 302467994 151233998 1 = 1)
    (second : r 302467994 151233998 1470197637 = 1)
    (third : r 302467994 151233998 1846377173 = 1)
    (close : r 302467994 151233998 4255830132 = 4558298126)
    (n : Nat) (hn : 2 ≤ n) (le : n ≤ 10000001) :
    FourAt n 4558298126 := by
  have sm : 0 < n ∧ n ≤ n+1 := by omega
  let d := 10000001-n
  have b := bound n n sm d
  have de : d+n=10000001 := by unfold d; omega
  have g := restart n n d 292467993
  rw [de,layer _ (by omega) (by omega)] at g
  have link (i : Nat) : r n n (d+292467993+i) = r 302467994 151233998 i := by
    rw [← restart n n (d+292467993) i,← g,show d+292467993+n=302467994 by omega]
  have e := link 1
  have f := link 1470197637
  have j := link 1846377173
  have h := link 4255830132
  rw [first] at e
  rw [second] at f
  rw [third] at j
  rw [close] at h
  refine ⟨d+292467993+4255830131,by omega,?_⟩
  exact four (a:=d+292467993) (b:=d+292467993+1470197636)
    (c:=d+292467993+1846377172) hn (by omega) (by omega) (by omega) e f j
    (by rw [h]; omega)
end Positive
#print axioms Positive.through

namespace Positive
theorem nextTwin {m : Nat} (hm : 2 ≤ m) (tw : Twin m) :
    ∃ i, r m 2 (i+1) = 1 := by
  apply Classical.byContradiction
  intro bad
  have silent : Quiet m m := by
    intro i h
    have eq := (meet_iff m m 2 i rfl).mpr ⟨i,by omega,h⟩
    obtain ⟨j,_,e⟩ := (meet_iff m 2 m i (by omega)).mp eq.symm
    exact bad ⟨j,e⟩
  have rig := rigid_of_quiet hm silent
  obtain ⟨k,u,v,p,q,d⟩ := tw
  exact d (funext fun i => (rig k u p i).trans (rig k v q i).symm)

-- No global finite decomposition hypothesis. Only m divisible by four
-- beyond a cutoff is sufficient for the existence of a rational witness.
theorem eventual (D n : Nat) (hi : D < n) (hn : 4 ≤ n) (div : n%4=0)
    (tw : ∀ m, D < m → m%4=0 → Twin m) : ManyInfinite n 2 := by
  rw [criterionInfinite n 2 (by omega)]
  have congruence (k : Nat) (hit : r n 2 (k+1) = 1) : (k+1+n+1)%4=0 := by
    have e := (greedy n 2 (by omega)).2.2 k
    rw [hit] at e
    have even : (r n 2 k)%2=0 ∨ (k+n)%2=1 := by
      cases k with
      | zero => left; simp [r]
      | succ k =>
        have h := (greedy n 2 (by omega)).2.2 k
        split at h <;> omega
    split at e <;> omega
  intro B
  induction B with
  | zero =>
    obtain ⟨i,h⟩ := nextTwin (by omega) (tw n hi div)
    exact ⟨i+1,by omega,h⟩
  | succ B ih =>
    obtain ⟨j,b,e⟩ := ih
    cases j with
    | zero => omega
    | succ k =>
      have a : r n 2 (k+1+1) = 2 := by rw [r,e]; split <;> omega
      obtain ⟨i,h⟩ := nextTwin (by omega) (tw (k+1+1+n) (by omega) (by have := congruence k e; omega))
      exact ⟨k+1+1+(i+1),by omega,by rw [← restart n 2 (k+1+1),a]; exact h⟩
end Positive
#print axioms Positive.eventual

namespace Positive
-- A finite suffix test suffices, with freely chosen depth L.
theorem filtered (D n L : Nat) (hi : D < n) (hn : 4 ≤ n) (large : 2^L*2 ≤ n)
    (start : Twin n)
    (tw : ∀ m, D < m → sieve (m-1-L) L → Twin m) : ManyInfinite n 2 := by
  rw [criterionInfinite n 2 (by omega)]
  have initial (i : Nat) (le : i ≤ L) : r n 2 i = 2^i*2 := by
    induction i with
    | zero => simp [r]
    | succ i ih =>
      have t := Nat.pow_le_pow_right (show 0 < 2 by decide) le
      rw [Nat.pow_succ'] at t
      rw [r,ih (by omega),Nat.pow_succ']
      split <;> omega
  intro B
  induction B with
  | zero =>
    obtain ⟨i,h⟩ := nextTwin (by omega) start
    exact ⟨i+1,by omega,h⟩
  | succ B ih =>
    obtain ⟨j,b,e⟩ := ih
    have le : L ≤ j := by
      by_cases u : j ≤ L
      · have := initial j u; omega
      omega
    have a : r n 2 (j+1) = 2 := by rw [r,e]; split <;> omega
    have s : sieve (j+1+n-1-L) L := by
      rw [show j+1+n-1-L = j-L+n by omega, sieve_iff]
      refine ⟨r n 2 (j-L),bound n 2 (by omega) _,?_⟩
      rw [restart,Nat.sub_add_cancel le,e]
    obtain ⟨i,h⟩ := nextTwin (by omega) (tw (j+1+n) (by omega) s)
    exact ⟨j+1+(i+1),by omega,by rw [← restart n 2 (j+1),a]; exact h⟩
end Positive
#print axioms Positive.filtered

namespace Positive
-- The single initial Twin follows from one term of the bounded computation.
theorem narrow (base : FourAt 2097152 4558298126)
    (future : ∀ m, 2097151 < m → sieve (m-21) 20 → Twin m) :
    ManyInfinite 2097152 2 := by
  obtain ⟨k,_,F,p,inj⟩ := base
  apply filtered 2097151 2097152 20 (by decide) (by decide) (by decide)
  · refine ⟨k,F true false,F false false,p _ _,p _ _,fun eq => ?_⟩
    have bad := (inj _ _ _ _ eq).1
    contradiction
  · intro m h s
    apply future m h
    rwa [show m-21=m-1-20 by omega]
end Positive
#print axioms Positive.narrow
