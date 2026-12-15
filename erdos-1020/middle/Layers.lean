import Std
/- Integer endpoint test only. The operator spectrum and the reduction
   to five possible degrees are proved on paper in LAYERS.md. -/
namespace FourTeams.Layers
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def bin (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => bin n k * (n-k) / (k+1)
def fall (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => fall n k * (n-k)

def mode (N s d : Nat) : Nat × Nat × Nat × Nat :=
  (fall s d * fall (N-s-1) d, fall (s+1) d * fall (N-s) d,
   fall (s+1) d, fall (N-s-1) d)

def test (r j h : Nat) : Bool :=
  let n := 4*r+1
  let m := 4*j-1
  let v := n-m
  let D := bin n r - bin (n-3) r
  let A := ((List.range j).map fun i => bin m i * bin v (r-i)).sum
  let B := bin m j * bin v (r-j)
  let g := D+1+A-bin n r
  let P := h+g
  0 < g && P < A && 3*B > 10*h && 10*(A-g) > 3*B &&
    [(1,0),(0,1),(2,0),(0,2),(1,1)].all fun (i,k) =>
      if i>j-1 || k>r-j then true else
      let (b,c,t,u) := mode m (j-1) i
      let (f,l,x,y) := mode v (r-j) k
      let z := if i+k==1 then (9*t*x-u*y)+(u*y-9*t*x) else 9*t*x+u*y
      P*(3*B-10*h)^2*c*l*(u*y)^2 > b*f*z^2*(A-P)*h*(B-h)

def checks (r : Nat) (values : List Nat) : Bool :=
  values.length == r && values.zipIdx.all fun (h,i) => test r (i+1) h

theorem eight : checks 8 [743789,649738,597389,580796,592797,639979,763430,1361625] := by decide
theorem nine : checks 9 [6648809,5748466,5222781,4997043,4981733,5170985,5649887,6800044,12171929] := by decide
#print axioms eight
#print axioms nine
end FourTeams.Layers
