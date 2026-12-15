module
public import UTZT.Score
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
namespace Further

-- The phase term alone blocks arbitrary changes to the other eight observables.
theorem quarkGate {d : ℝ} (hd : 75.34 < d) (u v w p q r s t : ℝ) :
    4 < UTZT.narrowScore u v w d p q r s t := by
  have a : (2 : ℝ) < (d - 69.16) / 3.09 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 3.09)).mpr
    rw [lt_sub_iff_add_lt]
    convert hd using 1; norm_num
  have b := mul_pos (sub_pos.mpr a) (show 0 < (d - 69.16) / 3.09 + 2 by linarith)
  unfold UTZT.narrowScore
  linarith only [b, sq_nonneg ((u-13.028)/0.034),sq_nonneg ((v-2.783)/0.034),
    sq_nonneg ((w-0.2408)/0.0074), sq_nonneg ((p-0.3036)/0.0064),
    sq_nonneg ((q-0.470)/0.014),sq_nonneg ((r-0.02249)/0.00057),
    sq_nonneg ((s-0.00007388)/0.00000078),sq_nonneg ((t-0.002509)/0.000025)]

theorem radial (x y p q a : ℝ) :
    (x*q-y*p)^2 ≤ ((a*x-p)^2+(a*y-q)^2)*(x^2+y^2) := by
  have e : ((a*x-p)^2+(a*y-q)^2)*(x^2+y^2) =
      (x*q-y*p)^2 + (a*(x^2+y^2)-p*x-q*y)^2 := by ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

-- Vacuum amplitude at x31=π/2. u+iv = exp(-2i x21)-1, h+ik = -2-q(u+iv).
-- (x,y) stands for (cos δ,sin δ). CP conjugation changes y to -y.
def power (a b u v h k x y : ℝ) : ℝ :=
  (a*u+b*(x*h+y*k))^2+(a*v+b*(x*k-y*h))^2

theorem expansion (a b u v h k x y : ℝ) (unit : x^2+y^2=1) :
    power a b u v h k x y =
      a^2*(u^2+v^2)+b^2*(h^2+k^2)+2*a*b*((u*h+v*k)*x+(u*k-v*h)*y) := by
  unfold power
  have e := congrArg (fun w : ℝ => b^2*(h^2+k^2)*w) unit
  linarith only [e]

theorem vacuumCoefficients (u v q : ℝ) (unit : (u+1)^2+v^2=1)
    (hu : u < 0) (hv : v ≠ 0) (hq : q < 1) :
    0 < u*(-2-q*u)+v*(-q*v) ∧ u*(-q*v)-v*(-2-q*u) ≠ 0 := by
  constructor
  · have e : u*(-2-q*u)+v*(-q*v) = (-2*u)*(1-q) := by
      have z := congrArg (fun w : ℝ => q*w) unit
      linarith only [z]
    rw [e]; exact mul_pos (by linarith) (by linarith)
  · rw [show u*(-q*v)-v*(-2-q*u)=2*v by ring]
    exact mul_ne_zero (by norm_num) hv

theorem decode (A B C x y z w : ℝ) (a : A ≠ 0) (b : B ≠ 0)
    (nu : C+A*x+B*y=C+A*z+B*w) (anti : C+A*x-B*y=C+A*z-B*w) :
    x=z ∧ y=w := by
  exact ⟨mul_left_cancel₀ a (show A*x=A*z by linarith),
    mul_left_cancel₀ b (show B*y=B*w by linarith)⟩

theorem oneInsufficient (A B C : ℝ) (h : A ≠ 0) :
    ∃ x y z w : ℝ, x^2+y^2=1 ∧ z^2+w^2=1 ∧
      C+A*x+B*y=C+A*z+B*w ∧ y ≠ w := by
  let s := Real.sqrt (A^2+B^2)
  have pos : 0 < A^2+B^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg B)
  have nz : s ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  have e : s^2 = A^2+B^2 := Real.sq_sqrt pos.le
  refine ⟨-B/s,A/s,B/s,-A/s,?_,?_,?_,?_⟩
  · rw [div_pow,div_pow,← add_div, neg_sq, add_comm,e,div_self pos.ne']
  · rw [div_pow,div_pow,← add_div, neg_sq, add_comm,e,div_self pos.ne']
  · ring
  · intro eq
    have t := (div_left_inj₀ nz).mp eq
    exact h (by linarith)
end Further

namespace Further
-- Reading intervals in meV, conditional on the two physical solutions.
def fits (light effective : ℝ) :=
  |light - 0.99145| ≤ 0.104 ∧ |effective - 1.229775| ≤ 0.000640

theorem jointFailure {W O : Type} (nine : W → O) (light effective J : W → ℝ)
    (x y : W) (e : nine x = nine y)
    (p : J x < 0) (q : 0 < J y)
    (a : 1.09512 ≤ light x ∧ light x ≤ 1.09513)
    (b : 0.88778 ≤ light y ∧ light y ≤ 0.88779)
    (c : 1.2291355 ≤ effective x ∧ effective x ≤ 1.2291356)
    (d : 1.2304147 ≤ effective y ∧ effective y ≤ 1.2304148) :
    fits (light x) (effective x) ∧ fits (light y) (effective y) ∧
    ¬ ∃ predict : O → ℝ → ℝ → Prop, ∀ w, fits (light w) (effective w) →
      (predict (nine w) 0.99145 1.229775 ↔ 0 < J w) := by
  have fx : fits (light x) (effective x) := by
    simp only [fits,abs_le]; constructor <;> constructor <;> linarith
  have fy : fits (light y) (effective y) := by
    simp only [fits,abs_le]; constructor <;> constructor <;> linarith
  refine ⟨fx,fy,?_⟩
  rintro ⟨f,h⟩
  have k := (h y fy).mpr q
  rw [← e] at k
  exact p.not_gt ((h x fx).mp k)

theorem threshold (v : ℝ) :
    (∃ t : ℝ, |t - 0.30324656| ≤ v*0.0064 ∧ |t - 0.2966468434| ≤ v*0.0064) ↔
    32998583/64000000 ≤ v := by
  simp only [abs_le]
  constructor
  · rintro ⟨t,h,k⟩
    linarith
  · intro h
    exact ⟨0.2999467017,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
end Further
