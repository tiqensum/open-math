import Std

/- Exact arithmetic for a fractional witness. Each weight is scaled by 3. -/
namespace FourTeams.Obstruction

def bin (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

def counts : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let v := counts n
    (List.range ((n+1)/4+1)).map (fun k =>
      v[k]?.getD 0 + if k = 0 then 0 else v[k-1]?.getD 0)

def check (r z total target exterior missing : Nat) : Bool :=
  let n := 4*r+1
  let K := bin (n-2) r
  (counts n)[r]?.getD 0 == z &&
  bin n r - bin (n-3) r == target &&
  2*(bin n r-z) == 3*total &&
  total > target &&
  2*(bin (n-3) r-z) ≥ 3*exterior &&
  K ≥ 3*missing

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem eight : check 8 1068012 8544096 8031231 841356 1361626 := by decide
theorem nine : check 9 8579560 77216040 71952364 7420240 12171930 := by decide

#print axioms eight
#print axioms nine
end FourTeams.Obstruction
