import Front
namespace Positive

-- The positive update takes both representatives of a pair to the same state.
theorem reduceLayer
    (rep : ∀ x, 0 < x → x ≤ 50000001 →
      r 100000001 x 202467993 = 151233998)
    (x : Nat) (hx : 0<x) (le : x≤100000002) :
    r 100000001 x 202467993 = 151233998 := by
  by_cases a : x ≤ 50000001
  · exact rep x hx a
  have same : r 100000001 x 1 = r 100000001 (x-50000001) 1 := by
    simp only [r]; split <;> split <;> omega
  have eq := merge (n:=100000001) (x:=x) (m:=100000001) (y:=x-50000001)
    (i:=1) (j:=1) rfl same 202467992
  exact eq.trans (rep _ (by omega) (by omega))
theorem expanded
    (layer : ∀ x, 0 < x → x ≤ 100000002 →
      r 100000001 x 202467993 = 151233998)
    (first : r 302467994 151233998 1 = 1)
    (second : r 302467994 151233998 1470197637 = 1)
    (third : r 302467994 151233998 1846377173 = 1)
    (close : r 302467994 151233998 4255830132 = 4558298126)
    (n : Nat) (hn : 2 ≤ n) (le : n ≤ 100000001) :
    FourAt n 4558298126 := by
  have sm : 0 < n ∧ n ≤ n+1 := by omega
  let d := 100000001-n
  have b := bound n n sm d
  have de : d+n=100000001 := by unfold d; omega
  have g := restart n n d 202467993
  rw [de,layer _ (by omega) (by omega)] at g
  have link (i : Nat) : r n n (d+202467993+i) = r 302467994 151233998 i := by
    rw [← restart n n (d+202467993) i,← g,show d+202467993+n=302467994 by omega]
  have e := link 1
  have f := link 1470197637
  have j := link 1846377173
  have h := link 4255830132
  rw [first] at e
  rw [second] at f
  rw [third] at j
  rw [close] at h
  refine ⟨d+202467993+4255830131,by omega,?_⟩
  exact four (a:=d+202467993) (b:=d+202467993+1470197636)
    (c:=d+202467993+1846377172) hn (by omega) (by omega) (by omega) e f j
    (by rw [h]; omega)
end Positive
#print axioms Positive.expanded

namespace Positive
theorem outside (known : ∀ m, 2 ≤ m → m ≤ 100000001 → FourAt m 4558298126)
    (tail : ∀ m, 100000001 < m → candidate m → Twin m) : ManyInfinite 0 1 := by
  apply half
  intro m a c
  by_cases b : m ≤ 100000001
  · obtain ⟨k,_,F,p,inj⟩ := known m (by omega) b
    refine ⟨k,F true false,F false false,p _ _,p _ _,fun eq => ?_⟩
    have bad := (inj _ _ _ _ eq).1
    contradiction
  exact tail m (by omega) c
end Positive
#print axioms Positive.outside
