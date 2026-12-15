import Std
/- Arithmetic certificate. Combinatorial premises are explained in README.md. -/
namespace FourTeams
def bin (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

def cap (v r d : Nat) : Nat :=
  let k := r+1-d
  ((List.range d).map fun i =>
    ((List.range (i+1)).map fun b =>
      bin (k+2*i) (k+i+b) * bin (v-(k+2*i)) (r-(k+i+b)) *
      (if k+i+b ≤ r then 1 else 0)).sum).foldl max 0

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
abbrev Row := List Nat × Nat
def check (r d H : Nat) (rows : List Row) : Bool :=
  rows.all (fun (p,_) => p.length == 3 && p.all (· < r) &&
    (p.sum == d || p.sum + 1 == d)) &&
  (rows.map Prod.snd).sum == H &&
  (List.range r).all (fun i =>
    (rows.map fun (p,w) => p.count i * w).sum ==
    3 * (if i == 0 then 1 else 2) * bin d i * bin (3*r-2-d) (r-1-i))

theorem bases :
    bin 33 8 - bin 30 8 = 8031231 ∧ bin 22 7 = 170544 ∧
    cap 30 8 6 = 80730 ∧
    bin 37 9 - bin 34 9 = 71952364 ∧ bin 25 8 = 1081575 ∧
    cap 34 9 7 = 736281 := by decide
#print axioms bases
theorem test86 : check 8 6 329648 [([0, 0, 6], 96), ([0, 1, 5], 4320), ([0, 3, 3], 29808), ([1, 1, 3], 24384), ([1, 1, 4], 50400), ([1, 2, 3], 134400), ([2, 2, 2], 86240)] := by decide
#print axioms test86
theorem test97 : check 9 7 2119392 [([0, 0, 7], 108), ([0, 1, 6], 6426), ([0, 2, 5], 102816), ([0, 3, 4], 21816), ([1, 2, 4], 620784), ([1, 3, 3], 709398), ([2, 2, 2], 299376), ([2, 2, 3], 358668)] := by decide
#print axioms test97
theorem test87 : check 8 7 334653 [([0, 0, 7], 6), ([0, 1, 6], 630), ([0, 3, 4], 18663), ([1, 1, 5], 13230), ([1, 2, 4], 76887), ([1, 3, 3], 106233), ([2, 2, 2], 63483), ([2, 2, 3], 55521)] := by decide
#print axioms test87
theorem test88 : check 8 8 337656 [([0, 1, 7], 48), ([0, 4, 4], 10248), ([1, 1, 6], 2352), ([1, 2, 5], 30576), ([1, 3, 3], 96576), ([1, 3, 4], 12240), ([2, 2, 4], 120144), ([2, 3, 3], 65472)] := by decide
#print axioms test88
theorem test98 : check 9 8 2138840 [([0, 0, 8], 6), ([0, 1, 7], 816), ([0, 4, 4], 72102), ([1, 1, 5], 228480), ([1, 1, 6], 22848), ([1, 2, 4], 269248), ([1, 3, 4], 160784), ([2, 2, 4], 425364), ([2, 3, 3], 959192)] := by decide
#print axioms test98
theorem test99 : check 9 9 2150280 [([0, 0, 8], 54), ([0, 1, 7], 3456), ([0, 3, 5], 35046), ([1, 1, 6], 60480), ([1, 2, 5], 58212), ([1, 4, 4], 435132), ([2, 2, 4], 505656), ([2, 2, 5], 330102), ([3, 3, 3], 722142)] := by decide
#print axioms test99
end FourTeams
