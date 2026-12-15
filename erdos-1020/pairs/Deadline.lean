import Std

/- Zero-based labels. An assignment replaces every entry by a weakly
   smaller label, preserving the list of slots. The output must be nodup. -/
namespace Deadline

abbrev Team := List Nat
def need (t : Nat) (a : Team) := a.countP fun x => decide (x < t)
def Fits (a : Team) := ∀ t, need t a ≤ t

inductive Earlier : Team → Team → Prop where
 | nil : Earlier [] []
 | cons {i j : Nat} {a b : Team} : i ≤ j → Earlier a b → Earlier (i::a) (j::b)

theorem Earlier.append {a b c d : Team} (h : Earlier a b) (h' : Earlier c d) :
    Earlier (a++c) (b++d) := by
  induction h with
  | nil => exact h'
  | cons l _ ih => exact .cons l ih

theorem split {x a b : Team} (h : Earlier x (a++b)) :
    ∃ u v, x = u++v ∧ Earlier u a ∧ Earlier v b := by
  induction a generalizing x with
  | nil => exact ⟨[],x,rfl,.nil,h⟩
  | cons j a ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons i _ y _ l rest =>
      obtain ⟨u,v,rfl,f,g⟩ := ih rest
      exact ⟨i::u,v,rfl,.cons l f,g⟩

theorem demand {x a : Team} (h : Earlier x a) (t : Nat) : need t a ≤ need t x := by
  unfold need
  induction h with
  | nil => exact Nat.le_refl _
  | cons l _ ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

theorem flat {a : Team} {t : Nat} (h : t ∉ a) : need (t+1) a = need t a := by
  unfold need
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [List.countP_cons, decide_eq_true_eq, ih h.2]
    split <;> split <;> omega

theorem distinctFits {a : Team} (h : a.Nodup) : Fits a := by
  intro t
  induction t generalizing a with
  | zero => simp [need]
  | succ t ih =>
    by_cases ht : t ∈ a
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem ht
      obtain ⟨absent,nd⟩ := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp h)
      have b := ih nd
      have f := flat absent
      unfold need at *
      rw [List.Perm.countP_eq _ List.perm_middle, List.countP_cons, f]
      simpa using b
    · rw [flat ht]
      exact Nat.le_succ_of_le (ih h)

theorem assign (n : Nat) (a : Team) (len : a.length = n) (ok : Fits a) :
    ∃ x : Team, Earlier x a ∧ x.Nodup ∧ ∀ i ∈ x, i < n := by
  induction n generalizing a with
  | zero =>
    have : a = [] := by simpa using len
    subst a
    exact ⟨[],.nil,by simp,by simp⟩
  | succ n ih =>
    have large : ∃ j ∈ a, n ≤ j := by
      apply Classical.byContradiction
      intro bad
      have e : need n a = a.length := by
        apply List.countP_eq_length.mpr
        intro j hj
        exact decide_eq_true (Nat.lt_of_not_ge (fun w => bad ⟨j,hj,w⟩))
      have := ok n
      omega
    obtain ⟨j,hj,l⟩ := large
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hj
    have smaller : Fits (u++v) := by
      intro t
      have := ok t
      simp only [need,List.countP_append,List.countP_cons] at *
      omega
    obtain ⟨x,he,nd,bd⟩ := ih (u++v) (by simpa [← Nat.add_assoc] using len) smaller
    obtain ⟨s,t,rfl,hs,ht⟩ := split he
    refine ⟨s++n::t,hs.append (.cons l ht),List.perm_middle.nodup_iff.mpr ?_,?_⟩
    · exact List.nodup_cons.mpr ⟨fun hn => Nat.lt_irrefl n (bd n hn),nd⟩
    · intro i hi
      rw [List.perm_middle.mem_iff,List.mem_cons] at hi
      rcases hi with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (bd _ hm)

theorem exactTest (a : Team) : Fits a ↔ ∃ x : Team, Earlier x a ∧ x.Nodup := by
  constructor
  · intro h
    obtain ⟨x,hx,nd,_⟩ := assign _ a rfl h
    exact ⟨x,hx,nd⟩
  · rintro ⟨x,hx,nd⟩ t
    exact Nat.le_trans (demand hx t) (distinctFits nd t)

abbrev Family := Team → Prop
def Shifted (F : Family) := ∀ a b : Team, F a → Earlier b a → b.Nodup → F b
def NoMatching (F : Family) (n : Nat) :=
  ∀ x : List Team, x.length = n → (∀ a ∈ x, F a) → ¬ x.flatten.Nodup

theorem regroup {F : Family} (sh : Shifted F) (u : List Team)
    (inside : ∀ a ∈ u, F a) (x : Team) (e : Earlier x u.flatten) (nd : x.Nodup) :
    ∃ v : List Team, v.length = u.length ∧ (∀ a ∈ v, F a) ∧ v.flatten = x := by
  induction u generalizing x with
  | nil =>
    cases e
    exact ⟨[],rfl,by simp,rfl⟩
  | cons a u ih =>
    rw [List.flatten_cons] at e
    obtain ⟨s,t,rfl,hs,ht⟩ := split e
    have fs := sh a s (inside a (by simp)) hs (nd.sublist (List.sublist_append_left s t))
    obtain ⟨v,l,hv,rfl⟩ := ih (fun i hi => inside i (by simp [hi])) t ht
      (nd.sublist (List.sublist_append_right s t))
    exact ⟨s::v,by simp [l],fun b hb => by
      rcases List.mem_cons.mp hb with rfl|hm
      · exact fs
      · exact hv b hm,rfl⟩

theorem conflict {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    (u : List Team) (len : u.length = n) (fit : Fits u.flatten) :
    ¬ (∀ a ∈ u, F a) := by
  intro inside
  obtain ⟨x,e,nd⟩ := (exactTest _).mp fit
  obtain ⟨v,l,hv,rfl⟩ := regroup sh u inside x e nd
  exact no v (l.trans len) hv nd

theorem repeated (a : Team) (p t : Nat) :
    need t (List.replicate p a).flatten = p * need t a := by
  induction p with
  | zero => simp [need]
  | succ p ih =>
    unfold need at *
    simp only [List.replicate_succ,List.flatten_cons,List.countP_append,ih,Nat.succ_mul]
    omega

theorem pairTest (a b : Team) (p q : Nat) :
    (∀ t, p * need t a + q * need t b ≤ t) ↔
    ∃ x : Team, Earlier x (List.replicate p a ++ List.replicate q b).flatten ∧ x.Nodup := by
  rw [← exactTest,List.flatten_append]
  unfold Fits
  have eq (t : Nat) (u v : Team) : need t (u++v) = need t u + need t v :=
    List.countP_append
  simp only [eq,repeated]

noncomputable def bit (F : Family) (a : Team) : Nat := by
  classical
  exact if F a then 1 else 0

theorem pairBound {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    (a b : Team) (p q : Nat) (total : p+q=n)
    (capacity : ∀ t, p * need t a + q * need t b ≤ t) :
    bit F a + bit F b ≤ 1 := by
  classical
  have fit := (exactTest _).mpr ((pairTest a b p q).mp capacity)
  have h := conflict sh no _ (by simp [total]) fit
  by_cases ha : F a
  · have hb : ¬F b := by
      intro hb
      apply h
      intro c hc
      simp only [List.mem_append,List.mem_replicate] at hc
      rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact ha
      · exact hb
    simp [bit,ha,hb]
  · unfold bit
    simp [ha]
    split <;> omega
#print axioms exactTest
#print axioms pairTest
#print axioms conflict
#print axioms pairBound

theorem bitBound {F : Family} (a : Team) : bit F a ≤ 1 := by
  unfold bit
  split <;> omega

theorem totalBound {F : Family} (w : List Team) : (w.map (bit F)).sum ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have b := bitBound (F := F) a
    omega

theorem deficient {F : Family} (w : List Team) (h : ¬ (∀ a ∈ w, F a)) :
    (w.map (bit F)).sum < w.length := by
  induction w with
  | nil => exact False.elim (h (by simp))
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    by_cases ha : F a
    · have t := ih (fun rest => h (by simpa [ha] using rest))
      have b := bitBound (F := F) a
      omega
    · have t := totalBound (F := F) w
      simp [bit,ha] at *
      omega

theorem supportBound {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    (u w : List Team) (len : u.length = n) (fit : Fits u.flatten)
    (cover : ∀ a ∈ u, a ∈ w) : (w.map (bit F)).sum < w.length := by
  apply deficient
  intro hw
  exact conflict sh no u len fit (fun a ha => hw a (cover a ha))

theorem iffNoMatching {F : Family} (sh : Shifted F) (n : Nat) :
    NoMatching F n ↔
    ∀ u : List Team, u.length = n → Fits u.flatten → ¬ (∀ a ∈ u, F a) := by
  constructor
  · exact fun no => conflict sh no
  · exact fun h u len inside nd => h u len (distinctFits nd) inside

#print axioms supportBound
#print axioms iffNoMatching
end Deadline
