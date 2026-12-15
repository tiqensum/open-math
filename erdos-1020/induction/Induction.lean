import Std

/- Four-team matching, conditional induction. Labels are zero-based.
A blocked family has a prefix overload for every four edges (allow repeats).
The compression of an arbitrary matching-free family to this form is an
external premise. Deletion and link below are actual families of edges. -/
namespace FourTeams.Induction

abbrev Edge := List Nat
abbrev Family := List Edge

def Valid (r n : Nat) (a : Edge) : Prop :=
  a.length = r ∧ a.Pairwise (· > ·) ∧ ∀ x ∈ a, x < n

def Uniform (r n : Nat) (F : Family) := ∀ a ∈ F, Valid r n a

def demand (t : Nat) (a : Edge) := a.countP (fun x => decide (x < t))

def Blocked (F : Family) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ∃ t : Nat,
    t < demand t a + demand t b + demand t c + demand t d

theorem split {r n : Nat} {F : Family} (u : Uniform (r+1) (n+1) F)
    (nd : F.Nodup) :
    ∃ D L : Family, Uniform (r+1) n D ∧ Uniform r n L ∧ D.Nodup ∧ L.Nodup ∧
      (∀ a ∈ D, a ∈ F) ∧ (∀ a ∈ L, n :: a ∈ F) ∧ F.length = D.length + L.length := by
  induction F with
  | nil => exact ⟨[], [], by simp [Uniform]⟩
  | cons a F ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    obtain ⟨D,L,ud,ul,dn,ln,sd,sl,len⟩ := ih (fun b hb => u b (by simp [hb])) ht
    obtain ⟨la,pa,ba⟩ := u a (by simp)
    cases a with
    | nil => simp at la
    | cons x xs =>
      obtain ⟨gt, ps⟩ := List.pairwise_cons.mp pa
      have bx := ba x (by simp)
      simp only [List.length_cons, Nat.succ.injEq] at la
      by_cases eq : x = n
      · subst x
        refine ⟨D,xs :: L,ud,?_,dn,List.nodup_cons.mpr ⟨fun h => ha (sl xs h),ln⟩,
          fun b hb => List.mem_cons_of_mem _ (sd b hb),?_,by simp [len,Nat.add_assoc]⟩
        · intro b hb
          rcases List.mem_cons.mp hb with h|h
          · subst b; exact ⟨la,ps,gt⟩
          · exact ul b h
        · intro b hb
          rcases List.mem_cons.mp hb with h|h
          · simp [h]
          · exact List.mem_cons_of_mem _ (sl b h)
      · refine ⟨(x::xs)::D,L,?_,ul,List.nodup_cons.mpr ⟨fun h => ha (sd _ h),dn⟩,ln,
          ?_,fun b hb => List.mem_cons_of_mem _ (sl b hb),by simp [len,Nat.add_right_comm]⟩
        · intro b hb
          rcases List.mem_cons.mp hb with h|h
          · subst b
            refine ⟨by simp [la], pa, ?_⟩
            intro y hy
            rcases List.mem_cons.mp hy with h|h
            · omega
            · have := gt y h; omega
          · exact ud b h
        · intro b hb
          rcases List.mem_cons.mp hb with h|h
          · simp [h]
          · exact List.mem_cons_of_mem _ (sd b h)

theorem link_blocked {r n : Nat} {F L : Family} (large : 4*(r+1) ≤ n+1)
    (u : Uniform r n L) (sl : ∀ a ∈ L, n :: a ∈ F) (hf : Blocked F) : Blocked L := by
  intro a ha b hb c hc d hd
  obtain ⟨t,ht⟩ := hf _ (sl a ha) _ (sl b hb) _ (sl c hc) _ (sl d hd)
  have bound (z : Edge) (hz : z ∈ L) : demand t (n::z) ≤ r+1 := by
    simpa only [List.length_cons,(u z hz).1] using
      (List.countP_le_length (p := fun x : Nat => decide (x < t)) (l := n::z))
  have htn : ¬ n < t := by
    have := bound a ha
    have := bound b hb
    have := bound c hc
    have := bound d hd
    omega
  exact ⟨t,by simpa [demand,List.countP_cons,htn] using ht⟩

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,r+1 => choose n (r+1) + choose n r

theorem monotone (n r : Nat) : choose n r ≤ choose (n+1) r := by
  cases r <;> simp [choose]

def cover (r n : Nat) := choose n r - choose (n-3) r

theorem pascal (n r : Nat) (h : 3 ≤ n) :
    cover (r+1) (n+1) = cover (r+1) n + cover r n := by
  have m (b : Nat) : choose (n-3) b ≤ choose n b := by
    have := monotone (n-3) b
    have := monotone (n-3+1) b
    have last := monotone (n-3+1+1) b
    rw [show n-3+1+1+1=n by omega] at last
    omega
  have := m r
  have := m (r+1)
  unfold cover
  rw [show n+1-3=n-3+1 by omega,choose,choose]
  omega

def Bound (r n : Nat) : Prop :=
  ∀ F : Family, Uniform r n F → F.Nodup → Blocked F → F.length ≤ cover r n

def TailBound (r : Nat) := ∀ n : Nat, 4*r+1 ≤ n → Bound r n

theorem propagate {r : Nat} (prev : TailBound r)
    (base : Bound (r+1) (4*(r+1)+1)) : TailBound (r+1) := by
  intro n h
  induction h with
  | refl => exact base
  | @step n hn ih =>
    change 4*(r+1)+1 ≤ n at hn
    intro F u nd hf
    obtain ⟨D,L,ud,ul,dn,ln,sd,sl,len⟩ := split u nd
    have bd : Blocked D := fun a ha b hb c hc d hd =>
      hf a (sd a ha) b (sd b hb) c (sd c hc) d (sd d hd)
    have bl := link_blocked (by omega) ul sl hf
    rw [len,pascal n r (by omega)]
    exact Nat.add_le_add (ih D ud dn bd) (prev n (by omega) L ul ln bl)

theorem ranks89 (seven : TailBound 7)
    (eight : Bound 8 33) (nine : Bound 9 37) :
    TailBound 8 ∧ TailBound 9 := by
  have h8 := propagate seven eight
  exact ⟨h8, propagate h8 nine⟩

theorem allRanks {r : Nat} (seed : TailBound r)
    (diagonal : ∀ k, r < k → Bound k (4*k+1)) :
    ∀ k, r ≤ k → TailBound k := by
  intro k hk
  induction hk with
  | refl => exact seed
  | @step n hn ih => change r ≤ n at hn; exact propagate ih (diagonal _ (by omega))

#print axioms ranks89
#print axioms allRanks
end FourTeams.Induction
