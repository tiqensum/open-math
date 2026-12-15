import Std
/- Four disjoint teams and five distinguished players.
All counts are natural numbers. No assumption of independent blocks is needed. -/
namespace FourTeams.Trace

abbrev Marks := List (Fin 5)
abbrev Order (r : Nat) := List (Fin (4*r-4))
abbrev TeamTest (r : Nat) := Marks → Order r → Bool

def NoFour {r : Nat} (F : TeamTest r) : Prop :=
  ∀ a b c d A B C D, (a ++ b ++ c ++ d : Marks).Nodup →
    (A ++ B ++ C ++ D : Order r).Nodup →
    a.length + A.length = r → b.length + B.length = r →
    c.length + C.length = r → d.length + D.length = r →
    F a A → F b B → F c C → F d D → False

def Fits (r : Nat) (a b c d : Marks) : Prop :=
  (a ++ b ++ c ++ d).Nodup ∧
  a.length ≤ r ∧ b.length ≤ r ∧ c.length ≤ r ∧ d.length ≤ r ∧
  4 ≤ a.length + b.length + c.length + d.length

def Full {r : Nat} (L : Order r) := L.Nodup ∧ L.length = 4*r-4

def hit {r : Nat} (F : TeamTest r) (s : Marks) (i : Nat) (L : Order r) :=
  F s ((L.drop i).take (r - s.length))

theorem cannot_all_hit {r : Nat} {F : TeamTest r} (nf : NoFour F)
    {a b c d : Marks} (fit : Fits r a b c d) {L : Order r} (full : Full (r := r) L) :
    hit F a 0 L → hit F b (r-a.length) L →
    hit F c ((r-a.length)+(r-b.length)) L →
    hit F d ((r-a.length)+(r-b.length)+(r-c.length)) L → False := by
  obtain ⟨hd,ha,hb,hc,he,hs⟩ := fit
  obtain ⟨hn,hl⟩ := full
  intro A B C D
  unfold hit at A B C D
  simp only [List.drop_zero] at A
  refine nf _ _ _ _ _ _ _ _ hd ?_ ?_ ?_ ?_ ?_ A B C D
  · have h := hn.sublist (List.take_sublist
       ((r-a.length)+(r-b.length)+(r-c.length)+(r-d.length)) L)
    rw [List.take_add, List.take_add, List.take_add] at h
    exact h
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem sum_counts {α : Type} (f g h i : α → Bool) (L : List α)
    (avoid : ∀ x ∈ L, f x → g x → h x → i x → False) :
    L.countP f + L.countP g + L.countP h + L.countP i ≤ 3*L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have one := avoid x (by simp)
    have tail := ih (fun y hy => avoid y (by simp [hy]))
    simp only [List.countP_cons, List.length_cons]
    repeat' first | split | omega | exact False.elim (one (by assumption) (by assumption) (by assumption) (by assumption))

theorem trace_bound {r : Nat} {F : TeamTest r} (nf : NoFour F)
    {a b c d : Marks} (fit : Fits r a b c d)
    (orders : List (Order r)) (valid : ∀ L ∈ orders, Full (r := r) L) :
    orders.countP (hit F a 0) +
    orders.countP (hit F b (r-a.length)) +
    orders.countP (hit F c ((r-a.length)+(r-b.length))) +
    orders.countP (hit F d ((r-a.length)+(r-b.length)+(r-c.length))) ≤
    3*orders.length :=
  sum_counts _ _ _ _ orders (fun L h => cannot_all_hit nf fit (valid L h))

def rotateBy {α : Type} (n : Nat) (l : List α) := l.drop n ++ l.take n

def Balanced {r : Nat} (orders : List (Order r)) :=
  (∀ L ∈ orders, Full (r := r) L) ∧
  ∀ n, (orders.map (rotateBy n)).Perm orders

theorem same_hits {r : Nat} (F : TeamTest r)
    (orders : List (Order r)) (bal : Balanced (r := r) orders)
    (s : Marks) (n : Nat) (room : n + (r-s.length) ≤ 4*r-4) :
    orders.countP (hit F s n) = orders.countP (hit F s 0) := by
  have h := List.Perm.countP_eq (hit F s 0) (bal.2 n)
  rw [List.countP_map] at h
  refine Eq.trans ?_ h
  apply List.countP_congr
  intro L hl
  have len := (bal.1 L hl).2
  have hle : r-s.length ≤ (L.drop n).length := by rw [List.length_drop]; omega
  simp only [Function.comp_apply, hit, rotateBy, List.drop_zero,
    List.take_append_of_le_length hle]

def mass {r : Nat} (F : TeamTest r) (orders : List (Order r)) (s : Marks) :=
  orders.countP (hit F s 0)

theorem trace_inequality {r : Nat} {F : TeamTest r} (nf : NoFour F)
    {a b c d : Marks} (fit : Fits r a b c d)
    (orders : List (Order r)) (bal : Balanced (r := r) orders) :
    mass F orders a + mass F orders b + mass F orders c + mass F orders d ≤
      3*orders.length := by
  have h := trace_bound nf fit orders bal.1
  obtain ⟨_,ha,hb,hc,hd,hs⟩ := fit
  rw [same_hits F orders bal b _ (by omega),
      same_hits F orders bal c _ (by omega),
      same_hits F orders bal d _ (by omega)] at h
  exact h

#print axioms trace_inequality
end FourTeams.Trace
