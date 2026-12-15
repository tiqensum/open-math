import UTZT.Phase
import UTZT.Contrast
open Real Set
namespace Further
-- Uniqueness under the invariant equations, independent of the arccos convention.
theorem normalized270 {δ X J K C : ℝ} (hd : δ ∈ Ico 0 (2*π))
    (hk : 0 < K) (hc : 0 < C) (hx : X = K*cos δ) (hj : J = C*sin δ)
    (zero : X = 0) (neg : J < 0) : δ = 3*π/2 := by
  have pos : 0 < δ := lt_of_le_of_ne hd.1 (by
    intro e
    rw [← e, sin_zero, mul_zero] at hj
    exact neg.ne hj)
  have p : 2*π-δ ∈ Ico 0 (2*π) := ⟨by linarith [hd.2],by linarith⟩
  have c : X = K*cos (2*π-δ) := by rw [cos_two_pi_sub,hx]
  have s : -J = C*sin (2*π-δ) := by rw [sin_two_pi_sub,hj,mul_neg]
  have v := UTZT.delta_eq_half_pi p hk hc c s zero (neg_pos.mpr neg)
  linarith

-- Given known mixing constants, equality of both powers recovers
-- both coordinates. The permitted circle need not be discretized.
theorem twoPowers (a b u v q x y z w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : u < 0) (hv : v ≠ 0) (hq : q < 1)
    (unit : (u+1)^2+v^2=1) (f : x^2+y^2=1) (g : z^2+w^2=1)
    (nu : power a b u v (-2-q*u) (-q*v) x y = power a b u v (-2-q*u) (-q*v) z w)
    (anti : power a b u v (-2-q*u) (-q*v) x (-y) = power a b u v (-2-q*u) (-q*v) z (-w)) :
    x=z ∧ y=w := by
  obtain ⟨t,h⟩ := vacuumCoefficients u v q unit hu hv hq
  have c : 2*a*b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hb.ne'
  rw [expansion _ _ _ _ _ _ _ _ f,expansion _ _ _ _ _ _ _ _ g] at nu
  rw [expansion _ _ _ _ _ _ _ _ (by rw [neg_sq,f]),
      expansion _ _ _ _ _ _ _ _ (by rw [neg_sq,g])] at anti
  have eq := mul_left_cancel₀ c (add_left_cancel nu)
  have er := mul_left_cancel₀ c (add_left_cancel anti)
  rw [mul_neg,mul_neg] at er
  exact ⟨mul_left_cancel₀ t.ne' (by linarith only [eq,er]),
    mul_left_cancel₀ h (by linarith only [eq,er])⟩
end Further
#print axioms Further.normalized270
#print axioms Further.twoPowers
