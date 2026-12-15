module

public import UTZT.Windows
public import UTZT.CKM
public import UTZT.Enclose

/-!
Interval certificates from the input decimals. The endpoints proposed in
Windows are checked by signs of determinants, not by accepting external
eigenvalues. The secant bounds isolate one root in each wide interval.
-/
@[expose] public section

namespace UTZT.B
open Set
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem chargedSigns :
    bLo ≤ bHi ∧ 0 < chargedResidual bLo ∧ chargedResidual bHi < 0 := by
  enclose []

theorem quarkSigns : CKMSigns := by
  unfold CKMSigns
  enclose []

def RegularInputs (b : ℝ) : Prop :=
  0 < realNormSq W ∧ 0 < ceSq b ∧ 0 < ce b ∧ b ≠ 1 ∧ 0 < r1 b ∧ r2 b ≠ 1 ∧
  (F b).a12.re ≠ 0 ∧ (F b).a33.re ≠ 0 ∧
  de1 ≠ (E b).a33.re ∧ de2 ≠ (E b).a33.re ∧ de3 ≠ (E b).a33.re

theorem regularInputs {b : ℝ} (hb : b ∈ Icc bLo bHi) : RegularInputs b := by
  unfold RegularInputs
  enclose [hb]

def Brackets (c : M) (l u p q r s : ℝ) : Prop :=
  c.det l * c.det u < 0 ∧ c.det p * c.det q < 0 ∧ c.det r * c.det s < 0

theorem wide {b m : ℝ} (hb : b ∈ Icc bLo bHi) (hm : m ∈ Icc mLo mHi) :
    Brackets (C b m) xLo xHi yLo yHi zLo zHi := by
  unfold Brackets
  enclose [hb,hm]

theorem secX {b m : ℝ} (hb : b ∈ Icc bLo bHi) (hm : m ∈ Icc mLo mHi)
    (u : ℝ) (hu : u ∈ Icc xLo xHi) (v : ℝ) (hv : v ∈ Icc xLo xHi) :
    (C b m).sec u v ≠ 0 := by
  enclose [hb,hm,hu,hv]

theorem secY {b m : ℝ} (hb : b ∈ Icc bLo bHi) (hm : m ∈ Icc mLo mHi)
    (u : ℝ) (hu : u ∈ Icc yLo yHi) (v : ℝ) (hv : v ∈ Icc yLo yHi) :
    (C b m).sec u v ≠ 0 := by
  enclose [hb,hm,hu,hv]

theorem secZ {b m : ℝ} (hb : b ∈ Icc bLo bHi) (hm : m ∈ Icc mLo mHi)
    (u : ℝ) (hu : u ∈ Icc zLo zHi) (v : ℝ) (hv : v ∈ Icc zLo zHi) :
    (C b m).sec u v ≠ 0 := by
  enclose [hb,hm,hu,hv]

theorem leftBrackets {b : ℝ} (hb : b ∈ Icc bLo bHi) :
    Brackets (C b mLo) xlLo xlHi ylLo ylHi zlLo zlHi := by
  unfold Brackets
  enclose [hb]

theorem rightBrackets {b : ℝ} (hb : b ∈ Icc bLo bHi) :
    Brackets (C b mHi) xrLo xrHi yrLo yrHi zrLo zrHi := by
  unfold Brackets
  enclose [hb]

theorem leftSign {b x y z : ℝ} (hb : b ∈ Icc bLo bHi) (hx : x ∈ Icc xlLo xlHi)
    (hy : y ∈ Icc ylLo ylHi) (hz : z ∈ Icc zlLo zlHi) : 0 < X b mLo x y z := by
  enclose [hb,hx,hy,hz]

theorem rightSign {b x y z : ℝ} (hb : b ∈ Icc bLo bHi) (hx : x ∈ Icc xrLo xrHi)
    (hy : y ∈ Icc yrLo yrHi) (hz : z ∈ Icc zrLo zrHi) : X b mHi x y z < 0 := by
  enclose [hb,hx,hy,hz]

def LeptonBox (b m x y z : ℝ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ mix13 b m x y z < 1 ∧ J b m x y z < 0 ∧ 0 < K b m x y z ∧
  mix12 b m x y z ∈ Icc 0.30236399107453 0.30236399107456 ∧
  mix23 b m x y z ∈ Icc 0.46677949370501 0.46677949370504 ∧
  mix13 b m x y z ∈ Icc 0.02254120728423 0.02254120728426 ∧
  y - x ∈ Icc 0.00007382659853 0.00007382659856 ∧
  z - x ∈ Icc 0.00251061315812 0.00251061315815

theorem leptonBox {b m x y z : ℝ} (hb : b ∈ Icc bLo bHi) (hm : m ∈ Icc mLo mHi)
    (hx : x ∈ Icc xLo xHi) (hy : y ∈ Icc yLo yHi) (hz : z ∈ Icc zLo zHi) :
    LeptonBox b m x y z := by
  unfold LeptonBox
  enclose [hb,hm,hx,hy,hz]

end UTZT.B
