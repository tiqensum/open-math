import Std
/- Standalone arithmetic for the finite tail cases. -/
namespace FourTeams.Tail
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def bin (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

def cap3 (v r : Nat) : Nat :=
  ((List.range (r-2)).map fun i =>
    ((List.range (i+1)).map fun b =>
      bin (3+2*i) (3+i+b) * bin (v-(3+2*i)) (r-(3+i+b)) *
      (if 3+i+b ≤ r then 1 else 0)).sum).foldl max 0

def ball (r N : Nat) : Nat :=
  ((List.range 4).map fun i => bin r i * bin N i).sum

def test (r n extra target : Nat) : Bool :=
  let N := n-3-r
  let M := bin N (r-1)
  cap3 (n-3) r < M && 2*ball r N < M &&
    target + 3*bin (N-(r-2)) (r-1) ≤ 2*M + extra

theorem eight : test 8 34 75936 467181 ∧ test 8 35 0 467181 ∧
    467181 ≤ bin 25 7 := by decide

theorem nine : test 9 38 476748 3281900 ∧ test 9 39 0 3281900 ∧
    test 9 40 0 3281900 ∧ 3281900 ≤ bin 29 8 := by decide

#print axioms eight
#print axioms nine
end FourTeams.Tail
