-- Exact binary numerators encode the real states as suprema of dyadics.
-- This is a relaxation: the seed need not be a natural number.
namespace RealSeed

def slot : Nat → Nat
  | 0 => 0
  | t+1 => slot t + t + 1

theorem ordered {s t : Nat} (h : s < t) : slot s + s < slot t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [slot]
    by_cases e : s=t
    · subst s; omega
    have := ih (by omega); omega

noncomputable def stream (j : Nat) : Bool := by
  classical
  exact decide (∃ t i, i ≤ t ∧ j = 2*(slot t+i) ∧ t.testBit i = true)

theorem odd (j : Nat) (hj : stream j = true) : stream (j+1) = false := by
  classical
  unfold stream at *
  obtain ⟨t,i,_,e,_⟩ := of_decide_eq_true hj
  apply decide_eq_false
  rintro ⟨u,v,_,f,_⟩
  omega

theorem readBit (t i : Nat) (h : i ≤ t) : stream (2*(slot t+i)) = t.testBit i := by
  classical
  unfold stream
  cases e : t.testBit i
  · apply decide_eq_false
    rintro ⟨u,v,hu,f,b⟩
    by_cases lt : t < u
    · have := ordered lt; omega
    by_cases gt : u < t
    · have := ordered gt; omega
    have eq : u=t := by omega
    subst u
    rw [show v=i by omega,e] at b
    contradiction
  · exact decide_eq_true ⟨t,i,h,rfl,e⟩

theorem copies (k x i : Nat) (hx : x < 2^k) (hi : i < k) :
    stream (2*slot (2^k+x) + 2*i) = x.testBit i := by
  rw [← Nat.mul_add,readBit (2^k+x) i (by have : k < 2^k := Nat.lt_two_pow_self; omega)]
  have e := Nat.testBit_mod_two_pow (2^k+x) k i
  rw [Nat.add_comm (2^k),Nat.add_mod_right,Nat.mod_eq_of_lt hx] at e
  simpa [hi,Nat.add_comm] using e.symm

theorem exponential (k : Nat) :
    ∃ start : Nat → Nat, ∀ x y, x < 2^k → y < 2^k →
      (∀ j, j < 2*k → stream (start x+j) = stream (start y+j)) → x=y := by
  refine ⟨fun x => 2*slot (2^k+x),?_⟩
  intro x y hx hy same
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · rw [← copies k x i hx h,← copies k y i hy h]; exact same (2*i) (by omega)
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (show x < 2^i by omega),Nat.testBit_lt_two_pow (show y < 2^i by omega)]

theorem ones (i : Nat) : ∃ j, stream (i+j) = true := by
  have h : i < 2^i := Nat.lt_two_pow_self
  refine ⟨2*(slot (2^i)+i)-i,?_⟩
  rw [show i+(2*(slot (2^i)+i)-i) = 2*(slot (2^i)+i) by omega, readBit _ _ (by omega),
    Nat.testBit_two_pow]
  simp

-- The index at step i is i+7. The next modulus is i+8.
-- For every i, the state is sup_t (num i t / 2^t).
noncomputable def num (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => num (i+1) t + if stream i then (i+8)*2^t else 0

theorem mono (i t : Nat) : 2*num i t ≤ num i (t+1) := by
  induction t generalizing i with
  | zero => simp [num]
  | succ t ih =>
    rw [num, num] 
    have := ih (i+1)
    split
    · rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm ((i+8)*2^t) 2]; omega
    · omega

theorem bound (i t : Nat) : num i t ≤ (i+6)*2^t := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    cases t with
    | zero => simp [num]
    | succ t =>
      rw [num]
      cases e : stream i
      · have h := ih t (by omega) (i+1)
        simp only [Bool.false_eq_true,if_false, Nat.pow_succ, ← Nat.mul_assoc]
        have le : i+1+6 ≤ (i+6)*2 := by omega
        have := Nat.mul_le_mul_right (2^t) le
        rw [Nat.mul_right_comm (i+6)]
        omega
      · rw [if_pos rfl]
        cases t with
        | zero => simp [num]; omega
        | succ t =>
          have h := ih t (by omega) (i+1+1)
          rw [num,odd i e]
          simp only [Bool.false_eq_true,if_false,Nat.add_zero]
          have le : (i+1+1+6)+(i+8)*2 ≤ (i+6)*4 := by omega
          have a := Nat.mul_le_mul_right (2^t) le
          rw [Nat.add_mul,Nat.mul_assoc (i+8), Nat.mul_assoc (i+6),
              ← Nat.pow_succ',show 4*2^t=2^(t+1+1) by
                rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]] at a
          exact Nat.le_trans (Nat.add_le_add_right h _) a

theorem positive (i : Nat) : ∃ t, 0 < num i t := by
  obtain ⟨j,h⟩ := ones i
  refine ⟨j+1,?_⟩
  induction j generalizing i with
  | zero => simp at h; simp [num,h]
  | succ j ih =>
    have prev := ih (i+1) (by rw [show i+1+j=i+(j+1) by omega]; exact h)
    rw [num]
    omega

theorem exactStep (i t : Nat) :
    num i (t+1) % ((i+8)*2^t) = num (i+1) t ∧
    decide ((i+8)*2^t ≤ num i (t+1)) = stream i := by
  have pos := Nat.two_pow_pos t
  have h := bound (i+1) t
  have b := Nat.mul_lt_mul_of_pos_right (show i+1+6 < i+8 by omega) pos
  have lt : num (i+1) t < (i+8)*2^t := by omega
  rw [num]
  cases e : stream i
  · simp [Nat.mod_eq_of_lt lt, Nat.not_le_of_gt lt]
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt lt]
end RealSeed
#print axioms RealSeed.exponential
#print axioms RealSeed.mono
#print axioms RealSeed.bound
#print axioms RealSeed.positive
#print axioms RealSeed.exactStep
namespace Third
def z : Nat → Nat
 | 0 => 1
 | i+1 => (2*z i) % (3*(i+8))
theorem survives (i : Nat) : z i % 3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [z, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
    omega
end Third
#print axioms Third.survives
namespace RealSeed
theorem oddZero (j : Nat) : stream (2*j+1) = false := by
  classical
  unfold stream
  apply decide_eq_false
  rintro ⟨u,v,_,f,_⟩
  omega

-- The real initial state is between 40/32 and 51/32.
theorem seedBounds (t : Nat) :
    40*2^t ≤ num 0 (t+5) ∧ num 0 (t+5) ≤ 51*2^t := by
  have e0 : stream 0 = false := readBit 0 0 (by decide)
  have e1 : stream 1 = false := oddZero 0
  have e2 : stream 2 = true := readBit 1 0 (by decide)
  have e3 : stream 3 = false := oddZero 1
  have e4 : stream 4 = false := readBit 1 1 (by decide)
  have h := bound 5 t
  simp only [num, Nat.reduceAdd, e0,e1,e2,e3,e4, Bool.false_eq_true,if_false,
    if_true,Nat.add_zero,Nat.pow_succ,← Nat.mul_assoc]
  omega
end RealSeed
#print axioms RealSeed.seedBounds
namespace RealSeed
theorem slotFormula (t : Nat) : 2*slot t = t*(t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [slot, Nat.mul_add, Nat.mul_add, ih, Nat.add_mul (t) 1 (t+1+1),Nat.mul_add t (t+1) 1]
    omega

-- The starts lie in exactly the earlier A = 1, w = 4d+9 prefix.
theorem finitePrefix (d K : Nat) (e : K = 2^d) (h : d+1 < K) :
    ∃ start : Nat → Nat,
    (∀ x, x ≤ K → 1 ≤ start x ∧ start x ≤ (K+1)*(K+4*d+9)) ∧
    (∀ x y, x ≤ K → y ≤ K →
      (∀ j, j < 4*d+9 → stream (start x+j) = stream (start y+j)) → x=y) := by
  refine ⟨fun x => 2*slot (d+1+x), ?_, ?_⟩
  · intro x hx
    simp only [slotFormula]
    constructor
    · exact Nat.mul_pos (by omega) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul (show d+1+x ≤ K+d+1 by omega)
       (show d+1+x+1 ≤ K+d+2 by omega))
    have a := Nat.mul_le_mul_left d (show d ≤ K by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul, Nat.mul_comm d K,
      Nat.mul_left_comm K 4 d] at *
    omega
  · intro x y hx hy same
    have eq : d+1+x=d+1+y := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < d+1
      · have b := same (2*i) (by omega)
        rw [← Nat.mul_add,← Nat.mul_add,readBit _ _ (by omega),readBit _ _ (by omega)] at b
        exact b
      have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show d+1 ≤ i by omega)
      rw [Nat.pow_succ,← e] at a
      rw [Nat.testBit_lt_two_pow (show d+1+x < 2^i by omega),
          Nat.testBit_lt_two_pow (show d+1+y < 2^i by omega)]
    omega
end RealSeed
#print axioms RealSeed.finitePrefix
