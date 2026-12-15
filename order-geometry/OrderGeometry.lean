import Std

namespace OrderWitness

abbrev P := Fin 3

-- Strict order on the three points. No distance is an input.
def earlier (x y : P) : Prop := x.val < y.val

theorem strictTotal :
    (∀ x, ¬ earlier x x) ∧
    (∀ x y z, earlier x y → earlier y z → earlier x z) ∧
    (∀ x y, x ≠ y → earlier x y ∨ earlier y x) := by
  unfold earlier
  decide

-- Ordinary metric axioms with natural-valued distances.
def Metric {A : Type} (d : A → A → Nat) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

def discrete {A : Type} [DecidableEq A] (x y : A) : Nat :=
  if x = y then 0 else 1

theorem discreteMetric (A : Type) [DecidableEq A] :
    Metric (discrete (A := A)) := by
  unfold Metric discrete
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y <;> simp [h]
  · intro x y
    by_cases h : x = y
    · subst y
      rfl
    · simp [h, Ne.symm h]
  · intro x y z
    by_cases h : x = y
    · subst y
      simp
    · simp only [if_neg h]
      split <;> omega

theorem metricAvailable (A : Type) : ∃ d : A → A → Nat, Metric d := by
  classical
  exact ⟨discrete, discreteMetric A⟩

def line (x y : P) : Nat := (x.val - y.val) + (y.val - x.val)

def Middle (d : P → P → Nat) : Prop :=
  d 0 2 = d 0 1 + d 1 2

-- Same ordered triple, different answers to whether 1 lies on a shortest path.
theorem orderUnderdeterminesBetweenness :
    earlier 0 1 ∧ earlier 1 2 ∧
    ∃ d e : P → P → Nat, Metric d ∧ Metric e ∧ Middle d ∧ ¬ Middle e := by
  refine ⟨by unfold earlier; decide, by unfold earlier; decide, line, discrete, ?_, discreteMetric P, ?_, ?_⟩
  · unfold Metric
    decide
  · unfold Middle
    decide
  · unfold Middle
    decide

end OrderWitness

namespace Geometry

/-- A strict ranking of all distinct points. -/
structure Ranking (X : Type) (r : X → X → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ a b c, r a b → r b c → r a c
  total : ∀ a b, a ≠ b → r a b ∨ r b a

def Invariant {X : Type} (f : X → X) (r : X → X → Prop) : Prop :=
  ∀ a b, r a b ↔ r (f a) (f b)

/-- Any symmetry exchanging two distinct points obstructs invariant ranking. -/
theorem exchange_obstruction {X : Type} {f : X → X} {a b : X}
    (hne : a ≠ b) (ha : f a = b) (hb : f b = a) :
    ¬ ∃ r, Ranking X r ∧ Invariant f r := by
  rintro ⟨r, hr, hi⟩
  have h := hi a b
  rw [ha, hb] at h
  rcases hr.total a b hne with hab | hba
  · exact hr.irrefl a (hr.trans a b a hab (h.mp hab))
  · exact hr.irrefl b (hr.trans b a b hba (h.mpr hba))

def d (a b : Bool) : Nat := if a = b then 0 else 1

theorem metric :
    (∀ a b, d a b = 0 ↔ a = b) ∧
    (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a c ≤ d a b + d b c) := by decide

def Symmetry (f : Bool → Bool) : Prop :=
  (∀ a, f (f a) = a) ∧ (∀ a b, d (f a) (f b) = d a b)

theorem flip_symmetry : Symmetry Bool.not := by unfold Symmetry; decide

theorem no_canonical_ranking :
    ¬ ∃ r, Ranking Bool r ∧ ∀ f, Symmetry f → Invariant f r := by
  rintro ⟨r, hr, hi⟩
  exact exchange_obstruction (f := Bool.not) (a := false) (b := true)
    (by decide) rfl rfl ⟨r, hr, hi Bool.not flip_symmetry⟩

/-- With a choice of orientation, a ranking does exist. -/
theorem chosen_ranking : Ranking Bool (fun a b => a = false ∧ b = true) := by
  constructor <;> decide

structure PartialRanking (X : Type) (r : X → X → Prop) : Prop where
  refl : ∀ x, r x x
  antisymm : ∀ x y, r x y → r y x → x = y
  trans : ∀ x y z, r x y → r y z → r x z

theorem equality_survives :
    PartialRanking Bool Eq ∧ ∀ f, Symmetry f → Invariant f Eq := by
  constructor
  · exact ⟨fun _ => rfl, fun _ _ h _ => h, fun _ _ _ h k => h.trans k⟩
  · intro f hf a b
    constructor
    · exact congrArg f
    · intro h
      exact (hf.1 a).symm.trans ((congrArg f h).trans (hf.1 b))

/-- In this example equality is the only invariant partial order. -/
theorem only_equality {r : Bool → Bool → Prop} (hr : PartialRanking Bool r)
    (hi : Invariant Bool.not r) : ∀ a b, r a b ↔ a = b := by
  intro a b
  constructor
  · intro h
    apply hr.antisymm a b h
    cases a <;> cases b
    · exact hr.refl _
    · exact (hi false true).mp h
    · exact (hi true false).mp h
    · exact hr.refl _
  · intro h
    subst b
    exact hr.refl _

end Geometry


namespace OrderWitness
def stretched (x y : P) : Nat := line x y + line x y
def Compatible (d : P → P → Nat) :=
  ∀ x y z, earlier x y → earlier y z → d x z = d x y + d y z

theorem compatibleDifferentScales :
    Metric line ∧ Metric stretched ∧ Compatible line ∧ Compatible stretched ∧
    line 0 2 ≠ stretched 0 2 := by
  unfold Metric Compatible earlier
  decide

-- A comparison of segments is available even without ranking points.
theorem segmentComparison {A : Type} (d : A → A → Nat) (f : A → A)
    (h : ∀ x y, d (f x) (f y) = d x y) (a b c e : A) :
    (d (f a) (f b) ≤ d (f c) (f e) ↔ d a b ≤ d c e) := by
  rw [h,h]
end OrderWitness
#print axioms OrderWitness.strictTotal
#print axioms OrderWitness.discreteMetric
#print axioms OrderWitness.metricAvailable
#print axioms OrderWitness.orderUnderdeterminesBetweenness
#print axioms Geometry.exchange_obstruction
#print axioms Geometry.metric
#print axioms Geometry.flip_symmetry
#print axioms Geometry.no_canonical_ranking
#print axioms Geometry.chosen_ranking
#print axioms Geometry.equality_survives
#print axioms Geometry.only_equality
#print axioms OrderWitness.compatibleDifferentScales
#print axioms OrderWitness.segmentComparison

