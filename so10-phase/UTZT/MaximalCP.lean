module

public import UTZT.Crossing
public import UTZT.Contrast
public import UTZT.ChargedUnique

/-!
# An exact 270° crossing with a bounded nine-term score

The real-valued equations are those of the fixed-scale calculation at B.
Only the coefficient m_L varies from the tabulated point. The unknown b
is solved first, independently of m_L. The three ordered squared masses
solve the same characteristic equation at the same m_L.
-/
@[expose] public section

namespace UTZT.B
open Set

theorem phaseNegative {X J K : ℝ} (_hK : 0 < K) (hX : X = 0) (hJ : J < 0) :
    phaseOf X J K = 3 * Real.pi / 2 := by
  rw [phaseOf, ite_eq_right (not_lt.mpr hJ.le),hX,zero_div,Real.arccos_zero]
  ring

/-- Existence for the explicit inputs in Quarks, without interval or
continuity hypotheses. The four quark angles are in degrees. The lepton
phase is in radians and the squared masses are in eV². -/
theorem maximalCP :
    ∃ b m x y z u v w d : ℝ,
      b ∈ Icc bLo bHi ∧ chargedResidual b = 0 ∧ RegularInputs b ∧
      b ∈ Icc (-1.394780) (-1.394779) ∧
      (∀ a ∈ Icc (-1.394780) (-1.394779), chargedResidual a = 0 → a = b) ∧
      m ∈ Icc 14.01484025932276001422285 14.01484025932276001422288 ∧
      0 < x ∧ x < y ∧ y < z ∧
      (C b m).det x = 0 ∧ (C b m).det y = 0 ∧ (C b m).det z = 0 ∧
      u ∈ Icc 13.0360706739 13.0360706742 ∧ v ∈ Icc 2.7805496668 2.7805496671 ∧
      w ∈ Icc 0.2407120435 0.2407120438 ∧ d ∈ Icc 75.3733374445 75.3733374448 ∧
      CKMEq u v w d ∧ LeptonBox b m x y z ∧
      X b m x y z = 0 ∧ J b m x y z < 0 ∧ 0 < K b m x y z ∧
      phaseOf (X b m x y z) (J b m x y z) (K b m x y z) = 3 * Real.pi / 2 ∧
      narrowScore u v w d (mix12 b m x y z) (mix23 b m x y z)
        (mix13 b m x y z) (y - x) (z - x) < 4.21209 ∧
      (∀ a h i p q r s t : ℝ, 4 < narrowScore a h i d p q r s t) := by
  obtain ⟨b,hb,eb⟩ := chargedRoot
  have hwid : b ∈ Icc (-1.394780) (-1.394779) := by enclose [hb]
  obtain ⟨m,hm,x,y,z,hs,hX,box⟩ := crossing hb
  obtain ⟨_,ex,_,ey,_,ez⟩ := hs
  obtain ⟨u,v,w,d,hu,hv,hw,hd,hq⟩ := exists_ckm quarkSigns
  have ⟨hx,hxy,hyz,hp,hJ,hK,h12,h23,h13,h21,h31⟩ := box
  exact ⟨b,m,x,y,z,u,v,w,d,hb,eb,regularInputs hb,hwid,
    fun _ ha ea => chargedUnique ha hwid ea eb,hm,hx,hxy,hyz,ex,ey,ez,hu,hv,hw,hd,hq,
    box,hX,hJ,hK,phaseNegative hK hX hJ,
    narrow_bound hu hv hw hd h12 h23 h13 h21 h31,
    Further.quarkGate (lt_of_lt_of_le (by norm_num : (75.34 : ℝ) < 75.3733374445) hd.1)⟩

#print axioms maximalCP

end UTZT.B
