import Deadline
namespace Deadline

def conflictPair (n : Nat) (a b : Team) :=
  ∃ p q : Nat, p+q=n ∧ ∀ t, p * need t a + q * need t b ≤ t

theorem edge {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    {a b : Team} (h : conflictPair n a b) :
    bit F a + bit F b ≤ 1 := by
  obtain ⟨p,q,total,ok⟩ := h
  exact pairBound sh no a b p q total ok

theorem clique {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    {w : List Team} (h : w.Pairwise (conflictPair n)) :
    (w.map (bit F)).sum ≤ 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨edges,tail⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons,List.sum_cons]
    by_cases ha : bit F a = 0
    · simpa [ha] using ih tail
    · have z : ∀ b ∈ w, bit F b = 0 := by
        intro b hb
        have := edge sh no (edges b hb)
        omega
      have zs : (w.map (bit F)).sum = 0 := by
        clear edges ih tail h
        induction w with
        | nil => rfl
        | cons b u step =>
          simp only [List.map_cons,List.sum_cons,z b (by simp),Nat.zero_add]
          exact step (fun i hi => z i (by simp [hi]))
      rw [zs,Nat.add_zero]
      exact bitBound _

def Path (n : Nat) : Team → List Team → Team → Prop
  | a,[],b => conflictPair n a b
  | a,c::w,b => conflictPair n a c ∧ Path n c w b

theorem path {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    (a b : Team) (w : List Team) (h : Path n a w b) :
    bit F a + 2 * (w.map (bit F)).sum + bit F b ≤ w.length + 1 := by
  induction w generalizing a with
  | nil =>
    rw [Path] at h
    simpa using edge sh no h
  | cons c w ih =>
    rw [Path] at h
    have := edge sh no h.1
    have := ih c h.2
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem cycle {F : Family} {n : Nat} (sh : Shifted F) (no : NoMatching F n)
    (a : Team) (w : List Team) (h : Path n a w a) :
    ((a::w).map (bit F)).sum ≤ (a::w).length / 2 := by
  have := path sh no a a w h
  simp only [List.map_cons,List.sum_cons,List.length_cons]
  omega
#print axioms clique
#print axioms cycle
end Deadline
