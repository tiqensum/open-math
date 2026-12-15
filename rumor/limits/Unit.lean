namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Realization
open OMA.S_oeis_a177356

def digit (n x i : Nat) : Bool := decide (i+1+n ≤ 2*rumorSeq 2 n x i)
def Emits (n x : Nat) (w : List Bool) : Prop :=
  (∀ i b, w[i]? = some b → digit n x i = b) ∧
  (∀ i, i ≤ w.length → 0 < rumorSeq 2 n x i)

theorem shift (n x i : Nat) :
    rumorSeq 2 n x (i+1) = rumorSeq 2 (n+1) (2*x % (n+1)) i := by
  induction i with
  | zero => simp [rumorSeq,Nat.add_comm]
  | succ i ih =>
    rw [rumorSeq, ih, rumorSeq, show i+1+1+n = i+1+(n+1) by omega]

theorem extend {n x : Nat} {w : List Bool} {b : Bool} (xp : 0 < x)
    (e : decide (n+1 ≤ 2*x) = b) (s : Emits (n+1) (2*x%(n+1)) w) :
    Emits n x (b :: w) := by
  constructor
  · intro i c hc
    cases i with
    | zero =>
      simp at hc
      subst c
      unfold digit
      rw [show 0+1+n = n+1 by omega]
      exact e
    | succ i =>
      simp at hc
      unfold digit
      rw [shift,show i+1+1+n = i+1+(n+1) by omega]
      exact s.1 i c hc
  · intro i hi
    cases i with
    | zero => exact xp
    | succ i =>
      rw [shift]
      exact s.2 i (by simpa using hi)

theorem interval (w : List Bool) (n M L : Nat)
    (large : 2^w.length*(M+L+3) ≤ n+w.length+2) :
    ∃ a, 0 < a ∧ a+L+M ≤ n ∧ ∀ x, a ≤ x → x ≤ a+L → Emits n x w := by
  induction w generalizing n M L with
  | nil =>
    simp at large
    refine ⟨1,by omega,by omega,?_⟩
    intro x lo _
    constructor
    · simp
    · intro i hi
      simp at hi
      subst i
      exact lo
  | cons b w ih =>
    simp only [List.length_cons,Nat.pow_succ,Nat.mul_assoc] at large
    obtain ⟨a,ap,an,h⟩ := ih (n+1) (2*M+2) (2*L+1) (by
      rw [show 2*M+2+(2*L+1)+3 = 2*(M+L+3) by omega]; omega)
    cases b with
    | false =>
      refine ⟨(a+1)/2,by omega,by omega,?_⟩
      intro x lo up
      apply extend (by omega) (by simp; omega)
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h _ (by omega) (by omega)
    | true =>
      refine ⟨(a+n+2)/2,by omega,by omega,?_⟩
      intro x lo up
      apply extend (by omega) (by simp; omega)
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      exact h _ (by omega) (by omega)

theorem anyWord (w : List Bool) (n : Nat)
    (large : 2^w.length*3 ≤ n+w.length+2) :
    ∃ x, 0 < x ∧ x ≤ n ∧ Emits n x w := by
  obtain ⟨a,h,k,g⟩ := interval w n 0 0 large
  exact ⟨a,h,k,g a (by omega) (by omega)⟩
end Realization
#print axioms Realization.anyWord

namespace Realization
open OMA.S_oeis_a177356

def Finishes (n x : Nat) (w : List Bool) : Prop :=
  Emits n x w ∧ rumorSeq 2 n x (w.length+1) = 0

-- For each finite word, an arithmetic progression of indices supports
-- that word with first zero exactly one step beyond it.
theorem stops (w : List Bool) (N M : Nat) :
    ∃ n a q, N ≤ n ∧ ∀ t : Nat, let m := n + 2^(w.length+1)*t
                                let x := a + (2*q+1)*t
                                0 < x ∧ x+M ≤ m ∧ Finishes m x w := by
  induction w generalizing N M with
  | nil =>
    refine ⟨2*(N+M)+1,N+M+1,0,by omega,?_⟩
    intro t
    simp only [List.length_nil, Nat.zero_add,Nat.pow_one,Nat.mul_zero,Nat.one_mul]
    refine ⟨by omega,by omega,⟨by simp,?_⟩,?_⟩
    · intro i hi; simp at hi; subst i; simp [rumorSeq]; omega
    · simp only [List.length_nil,rumorSeq,Nat.zero_add]
      rw [show 2*(N+M+1+t) = 1+(2*(N+M)+1+2*t) by omega, Nat.mod_self]
  | cons b w ih =>
    obtain ⟨n,a,q,lo,h⟩ := ih (N+1) (2*M+2)
    let s := 2^w.length
    have p : 0 < s := Nat.pow_pos (by decide)
    let c := if b then a+n else a
    let u := if b then q+s else q
    let e := c%2
    let l := n+2*s*e-1
    let r := (c+(2*u+1)*e)/2
    have er : 2*r = c+(2*u+1)*e := by
      unfold r e
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    refine ⟨l,r,u,by unfold l; omega,?_⟩
    intro t
    let m := l+2^(w.length+1+1)*t
    let x := r+(2*u+1)*t
    let y := a+(2*q+1)*(e+2*t)
    have em : m+1 = n + 2^(w.length+1)*(e+2*t) := by
      unfold m l
      rw [Nat.pow_succ',Nat.pow_succ' (m:=2) (n:=w.length),Nat.mul_add (2*2^w.length),Nat.mul_left_comm (2*2^w.length) 2,Nat.mul_assoc 2 (2*2^w.length)]
      unfold s; omega
    have hy := h (e+2*t)
    rw [← em] at hy
    change 0 < y ∧ y+(2*M+2) ≤ m+1 ∧ Finishes (m+1) y w at hy
    have lt : y < m+1 := by omega
    have ex : 2*x = (if b then y+(m+1) else y) := by
      unfold x y
      rw [Nat.mul_add, er, em,Nat.pow_succ']
      cases b <;> simp [u,c,s,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] <;> omega
    have xp : 0 < x := by split at ex <;> omega
    have xb : x+M ≤ m := by split at ex <;> omega
    have mod : 2*x%(m+1) = y := by
      rw [ex]; split
      · rw [Nat.add_mod_right,Nat.mod_eq_of_lt lt]
      · exact Nat.mod_eq_of_lt lt
    change 0 < x ∧ x+M ≤ m ∧ Finishes m x (b::w)
    refine ⟨xp,xb,extend xp ?_ ?_,?_⟩
    · cases b <;> simp at ex ⊢ <;> omega
    · rw [mod]; exact hy.2.2.1
    · rw [shift,mod]; exact hy.2.2.2

end Realization
#print axioms Realization.stops

namespace Realization
open OMA.S_oeis_a177356

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem size (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ]; omega

theorem membership (k : Nat) (w : List Bool) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem fullLength (k : Nat) : (words k).flatten.length = 2^k*k := by
  have h : (words k).map List.length = List.replicate (words k).length k :=
    List.map_eq_replicate_iff.mpr (fun w hw => (membership _ _).mp hw)
  rw [List.length_flatten,h,size]
  exact List.sum_replicate_nat

theorem allThenZero (k N : Nat) :
    ∃ n x, N ≤ n ∧ 0 < x ∧ x ≤ n ∧
    (∀ i, i ≤ 2^k*k → 0 < rumorSeq 2 n x i) ∧
    rumorSeq 2 n x (2^k*k+1) = 0 ∧
    ∀ w : List Bool, w.length = k → ∃ j, j+k ≤ 2^k*k ∧
      ∀ i b, w[i]? = some b → digit n x (j+i) = b := by
  obtain ⟨n,x,q,hn,h⟩ := stops (words k).flatten N 0
  have hx := h 0
  simp only [Nat.mul_zero,Nat.add_zero] at hx
  obtain ⟨xp,xn,⟨emit,alive⟩,dead⟩ := hx
  rw [fullLength] at alive dead
  refine ⟨n,x,hn,xp,xn,alive,dead,?_⟩
  intro w hw
  obtain ⟨s,t,e⟩ := List.mem_iff_append.mp ((membership k w).mpr hw)
  have total := fullLength k
  rw [e, List.flatten_append, List.flatten_cons] at total emit
  simp only [List.length_append] at total
  refine ⟨s.flatten.length,by omega,?_⟩
  intro i b hb
  apply emit
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).choose]
  exact hb

end Realization
#print axioms Realization.allThenZero

namespace Realization
open OMA.S_oeis_a177356

-- Decreasing a seed by e preserves its first k carry decisions provided
-- the final residue has more than 2^k e units left.
theorem lowerSeed (n x y e k : Nat) (eq : x = y+e)
    (room : 2^k*e < rumorSeq 2 n x k) :
    0 < rumorSeq 2 n y k ∧ rumorSeq 2 n x k = rumorSeq 2 n y k + 2^k*e ∧
    (∀ i, i ≤ k → 0 < rumorSeq 2 n y i) ∧
    (∀ i, i < k → digit n x i = digit n y i) := by
  induction k with
  | zero =>
    simp [rumorSeq] at room
    simp [rumorSeq,eq]; omega
  | succ k ih =>
    rw [rumorSeq,Nat.pow_succ',Nat.mul_assoc] at room
    have small := Nat.mod_le (2*rumorSeq 2 n x k) (k+1+n)
    obtain ⟨pos,diff,alive,words⟩ := ih (by omega)
    let m := k+1+n
    let d := 2*(2^k*e)
    have splitval : 2*rumorSeq 2 n x k = 2*rumorSeq 2 n y k + d := by unfold d; omega
    have same : 2*rumorSeq 2 n x k % m = 2*rumorSeq 2 n y k % m + d := by
      have bd := Nat.mod_lt (2*rumorSeq 2 n x k) (show 0<m by unfold m; omega)
      have gap : d < 2*rumorSeq 2 n x k % m := room
      have eqmod : 2*rumorSeq 2 n y k = (2*rumorSeq 2 n x k % m - d) + m * (2*rumorSeq 2 n x k / m) := by
        have h := Nat.mod_add_div (2*rumorSeq 2 n x k) m
        omega
      have rew := congrArg (fun a => a % m) eqmod
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 2*rumorSeq 2 n x k % m-d < m by omega)] at rew
      omega
    unfold m d at same
    have live : 0 < rumorSeq 2 n y (k+1) := by rw [rumorSeq]; omega
    refine ⟨live,by rw [rumorSeq,rumorSeq,Nat.pow_succ',Nat.mul_assoc]; exact same,?_,?_⟩
    · intro i hi
      by_cases h : i=k+1
      · rw [h]; exact live
      exact alive _ (by omega)
    · intro i hi
      by_cases h : i=k
      · subst i
        unfold digit
        by_cases hit : k+1+n ≤ 2*rumorSeq 2 n y k
        · simp [hit,show k+1+n ≤ 2*rumorSeq 2 n x k by omega]
        rw [Nat.mod_eq_of_lt (show 2*rumorSeq 2 n y k < k+1+n by omega)] at same
        have lt := Nat.mod_lt (2*rumorSeq 2 n x k) (show 0<k+1+n by omega)
        simp [hit,show ¬ k+1+n ≤ 2*rumorSeq 2 n x k by omega]
      exact words _ (by omega)

theorem finalHalf (n x k : Nat) (small : x ≤ n) (live : 0 < rumorSeq 2 n x k)
    (endZero : rumorSeq 2 n x (k+1) = 0) : 2*rumorSeq 2 n x k = k+1+n := by
  have bd : rumorSeq 2 n x k ≤ k+n := by
    cases k with
    | zero => simpa [rumorSeq] using small
    | succ k => rw [rumorSeq]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [rumorSeq] at endZero
  by_cases h : 2*rumorSeq 2 n x k < k+1+n
  · rw [Nat.mod_eq_of_lt h] at endZero; omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at endZero
  omega

theorem freely (w : List Bool) (N : Nat) :
    ∃ Y, ∀ y, Y ≤ y → ∃ m, N ≤ m ∧ y < m ∧ Emits m y w := by
  obtain ⟨n,a,q,hn,h⟩ := stops w N 1
  let step := 2*q+1
  let low := 2*(2^w.length*step)
  refine ⟨a+step*low,?_⟩
  intro y hy
  let t := (y-a)/step+1
  let x := a+step*t
  let m := n+2^(w.length+1)*t
  have hp : 0 < step := by unfold step; omega
  have div := Nat.mod_add_div (y-a) step
  have rem := Nat.mod_lt (y-a) hp
  have hx : y < x ∧ x-y ≤ step := by unfold x t; rw [Nat.mul_add,Nat.mul_one]; omega
  have large : low < t := by
    apply Nat.lt_of_not_ge; intro neg
    have := Nat.mul_le_mul_left step neg
    unfold x at hx; omega
  have up : low < m := by
    have := Nat.le_mul_of_pos_left t (Nat.pow_pos (show 0 < 2 by decide) (n:=w.length+1))
    unfold m; omega
  have bound : N ≤ m := by unfold m; omega
  have data : 0 < x ∧ x+1 ≤ m ∧ Finishes m x w := h t
  obtain ⟨_,xm,⟨bits,alive⟩,dead⟩ := data
  have half := finalHalf m x w.length (by omega) (alive _ (by omega)) dead
  have margin : 2^w.length*(x-y) < rumorSeq 2 m x w.length := by
    have := Nat.mul_le_mul_left (2^w.length) hx.2
    unfold low at up; omega
  obtain ⟨_,_,s,b⟩ := lowerSeed m x y (x-y) w.length (by omega) margin
  refine ⟨m,bound,by omega,?_,s⟩
  intro i c hc
  rw [← b i (List.getElem?_eq_some_iff.mp hc).choose]
  exact bits i c hc
end Realization

namespace Realization
open OMA.S_oeis_a177356

theorem twoPow (j : Nat) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    by_cases h : j = 0
    · subst j; decide
    omega

theorem warmup (n j : Nat) (h : 2^j < n+j) :
    rumorSeq 2 n 1 j = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ'] at h ⊢
    have := Nat.pow_pos (show (0:Nat)<2 by decide) (n:=j)
    rw [rumorSeq,ih (by omega), Nat.mod_eq_of_lt (by omega)]

theorem align (n x j k : Nat) :
    rumorSeq 2 n x (j+k) = rumorSeq 2 (n+j) (rumorSeq 2 n x j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq,show j+k+1+n=k+1+(n+j) by omega]

-- The seed stays fixed at one. Every sufficiently long initial doubling
-- run can be followed by any specified finite word, at some later start n.
theorem unit (w : List Bool) : ∃ J, ∀ j, J ≤ j →
    ∃ n, j < n ∧ (∀ i, i ≤ j → rumorSeq 2 n 1 i = 2^i) ∧
      (∀ i, i ≤ j+w.length → 0 < rumorSeq 2 n 1 i) ∧
      (∀ i b, w[i]? = some b → digit n 1 (j+i) = b) := by
  obtain ⟨J,h⟩ := freely w 0
  refine ⟨J,?_⟩
  intro j hj
  have power := twoPow j
  obtain ⟨m,_,hm,words⟩ := h (2^j) (by omega)
  let n := m-j
  have eq : n+j=m := by unfold n; omega
  have pre (i : Nat) (hi : i ≤ j) : rumorSeq 2 n 1 i = 2^i := by
    apply warmup
    have growth (l : Nat) (le : i ≤ l) : 2^i + (l-i) ≤ 2^l := by
      induction l with
      | zero => simp [show i=0 by omega]
      | succ l ih =>
        by_cases e : i=l+1
        · simp [e]
        have prev := ih (by omega)
        have := Nat.pow_pos (show (0:Nat)<2 by decide) (n:=l)
        rw [Nat.pow_succ']; omega
    have := growth j hi
    omega
  have tail (i : Nat) : rumorSeq 2 n 1 (j+i) = rumorSeq 2 m (2^j) i := by
    rw [align,pre j (by omega),eq]
  refine ⟨n,by omega,pre,?_,?_⟩
  · intro i hi
    by_cases early : i ≤ j
    · rw [pre i early]; exact Nat.pow_pos (by decide)
    rw [show i=j+(i-j) by omega,tail]; exact words.2 _ (by omega)
  · intro i b hb
    unfold digit
    rw [tail,show j+i+1+n=i+1+m by omega]; exact words.1 i b hb

theorem allUnit (k N : Nat) :
    ∃ n j, N ≤ n ∧ (∀ i, i ≤ j+2^k*k → 0 < rumorSeq 2 n 1 i) ∧
      ∀ w : List Bool, w.length = k → ∃ t, t+k ≤ 2^k*k ∧
        ∀ i b, w[i]? = some b → digit n 1 (j+(t+i)) = b := by
  obtain ⟨J,h⟩ := unit (words k).flatten
  obtain ⟨n,hn,_,live,emit⟩ := h (N+J) (by omega)
  rw [fullLength] at live
  refine ⟨n,N+J,by omega,live,?_⟩
  intro w hw
  obtain ⟨s,t,e⟩ := List.mem_iff_append.mp ((membership k w).mpr hw)
  have total := fullLength k
  rw [e,List.flatten_append,List.flatten_cons] at total emit
  simp only [List.length_append] at total
  refine ⟨s.flatten.length,by omega,?_⟩
  intro i b hb
  apply emit
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).choose]
  exact hb
end Realization
#print axioms Realization.freely
#print axioms Realization.unit
#print axioms Realization.allUnit
