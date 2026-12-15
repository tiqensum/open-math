import Std
namespace CoreBound
def bin (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => bin n k * (n-k) / (k+1)

def size (r : Nat) := bin (4*r-1) r
def need (r : Nat) := bin (4*r+1) r - bin (4*r-2) r + 1 - size r
def a (r i h : Nat) := 9*r*(r-i)*h*(size r-h)
def den (r i h : Nat) := a r i h + (3*r-1)*(3*r-1+i)*(size r-3*h)^2
def num (r i h : Nat) := bin (4*r-1) (r-i)*a r i h

def endpoint (r h : Nat) : Bool :=
  8*h < size r && 0 < need r &&
  2*num r 1 h*den r 2 h + num r 2 h*den r 1 h <
    (need r+h)*den r 1 h*den r 2 h

def rounding (r h : Nat) : Bool :=
  2*(num r 1 h / den r 1 h) + num r 2 h / den r 2 h < need r+h

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem eight : endpoint 8 909630 ∧ rounding 8 909631 ∧ rounding 8 909632 ∧
    need 8 + 909633 = 1052140 := by decide
theorem nine : endpoint 9 8072869 ∧ need 9 + 8072870 = 9417775 := by decide

theorem transfer (E H h b p q : Nat) (bpos : 0 < b) (hpos : 0 < H)
    (small : h ≤ H) (base : p < (E+H)*b)
    (cap : q*H*b ≤ h*p) (large : E+h ≤ q) (ep : 0 < E) : False := by
  have st := Nat.mul_le_mul_right b (Nat.mul_le_mul_right H large)
  have up := Nat.le_trans st cap
  have mix : h*((E+H)*b) ≤ (E+h)*H*b := by
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.add_mul E h H, Nat.mul_comm h E]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left E small) _)
  by_cases z : h = 0
  · subst h
    simp [Nat.ne_of_gt ep, Nat.ne_of_gt bpos, Nat.ne_of_gt hpos] at up
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ep hpos) bpos)) up
  · have lt := Nat.mul_lt_mul_of_pos_left base (by omega : 0 < h)
    exact (Nat.not_lt_of_le (Nat.le_trans mix up)) lt
#print axioms eight
#print axioms nine
#print axioms transfer
end CoreBound
