namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Weighted
open OMA.S_oeis_a177356

-- w 0 selects the first term (n+1)/2^(n+1).
def weighted (n : Nat) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2*weighted n w k + if w k then k+1+n else 0

-- Prefix error in units of 2^(-(n+k)).  The greatest possible tail
-- is (n+k+2) such units. This bracketing is equivalent to equality
-- of the limiting weighted binary expansion with x/2^n.
def Represents (n x : Nat) (w : Nat → Bool) : Prop :=
  ∀ k, weighted n w k ≤ 2^k*x ∧ 2^k*x ≤ weighted n w k + (k+n+2)

def Path (n x : Nat) (w : Nat → Bool) (r : Nat → Nat) : Prop :=
  r 0 = x ∧ (∀ k, r k ≤ k+n+2) ∧
    ∀ k, r (k+1) + (if w k then k+1+n else 0) = 2*r k

theorem telescope {n x : Nat} {w : Nat → Bool} {r : Nat → Nat}
    (h : Path n x w r) (k : Nat) : weighted n w k + r k = 2^k*x := by
  induction k with
  | zero => simp [weighted,h.1]
  | succ k ih =>
    have step := h.2.2 k
    rw [weighted,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

theorem represents_iff (n x : Nat) (w : Nat → Bool) :
    Represents n x w ↔ ∃ r, Path n x w r := by
  constructor
  · intro h
    refine ⟨fun k => 2^k*x - weighted n w k,by simp [weighted],?_,?_⟩
    · intro k; simp only; have := h k; omega
    · intro k
      simp only
      have a := h k
      have b := h (k+1)
      rw [weighted,Nat.pow_succ',Nat.mul_assoc] at b ⊢
      omega
  · rintro ⟨r,p⟩ k
    have := p.2.1 k
    rw [← telescope p k]
    omega

def carry (n x k : Nat) : Bool := decide (k+1+n ≤ 2*rumorSeq 2 n x k)

theorem bound (n x : Nat) (small : x ≤ n) (k : Nat) :
    rumorSeq 2 n x k ≤ k+n := by
  cases k with
  | zero => simpa [rumorSeq] using small
  | succ k => rw [rumorSeq]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem greedy (n x : Nat) (small : x ≤ n) :
    Path n x (carry n x) (rumorSeq 2 n x) := by
  refine ⟨rfl, fun k => by have := bound n x small k; omega, ?_⟩
  intro k
  have b := bound n x small k
  rw [rumorSeq,carry]
  by_cases h : k+1+n ≤ 2*rumorSeq 2 n x k
  · rw [if_pos (decide_eq_true h),Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [if_neg (fun e => h (of_decide_eq_true e)),Nat.mod_eq_of_lt (by omega)]
    omega


-- Denominator 2^M. Lists are written in strictly decreasing order.
def scaled (M : Nat) : List Nat → Nat
  | [] => 0
  | j::js => j * 2^(M-j) + scaled M js

def Finite261 (n : Nat) : Prop :=
  ∃ M : Nat, ∃ js : List Nat, n < M ∧ 2 ≤ js.length ∧ js.Pairwise (· > ·) ∧
    (∀ j ∈ js, n < j ∧ j ≤ M) ∧ scaled M js = n*2^(M-n)

def terms (n : Nat) (w : Nat → Bool) : Nat → List Nat
  | 0 => []
  | k+1 => if w k then (k+1+n)::terms n w k else terms n w k

theorem member (n : Nat) (w : Nat → Bool) (k j : Nat) (h : j ∈ terms n w k) :
    n < j ∧ j ≤ k+n := by
  induction k with
  | zero => simp [terms] at h
  | succ k ih =>
    rw [terms] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | e
      · omega
      · have := ih e; omega
    · have := ih h; omega

theorem descending (n : Nat) (w : Nat → Bool) (k : Nat) :
    (terms n w k).Pairwise (· > ·) := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms]
    split
    · apply List.pairwise_cons.mpr
      exact ⟨fun y hy => by have := member _ _ _ _ hy; omega,ih⟩
    · exact ih

theorem double (M : Nat) (js : List Nat) (h : ∀ j ∈ js, j ≤ M) :
    scaled (M+1) js = 2 * scaled M js := by
  induction js with
  | nil => simp [scaled]
  | cons j js ih =>
    have le := h j (by simp)
    rw [scaled,scaled,ih (fun u hu => h u (by simp [hu])),
      show M+1-j=M-j+1 by omega,Nat.pow_succ',Nat.mul_left_comm j 2,Nat.mul_add]

theorem evaluate (n : Nat) (w : Nat → Bool) (k : Nat) :
    scaled (k+n) (terms n w k) = weighted n w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have twice := double (k+n) (terms n w k) (fun j h => (member _ _ _ _ h).2)
    rw [ih,show k+n+1=k+1+n by omega] at twice
    cases h : w k <;> simp [terms,h,weighted,scaled,twice,Nat.add_comm (k+1+n)]

theorem atLeastOne (n : Nat) (w : Nat → Bool) (h : w 0 = true) (k : Nat) :
    1 ≤ (terms n w (k+1)).length := by
  induction k with
  | zero => simp [terms,h]
  | succ k ih =>
    rw [terms]; split
    · simp
    · exact ih

theorem finite_of_stop (n : Nat) (hn : 2 ≤ n) (hit : ∃ k, rumorSeq 2 n n k = 0) :
    Finite261 n := by
  obtain ⟨k,h⟩ := hit
  have pos : ∃ j, rumorSeq 2 n n j ≠ 0 ∧ rumorSeq 2 n n (j+1) = 0 := by
    induction k with
    | zero => change n=0 at h; omega
    | succ k ih =>
      by_cases z : rumorSeq 2 n n k = 0
      · exact ih z
      · exact ⟨k,z,h⟩
  obtain ⟨j,live,dead⟩ := pos
  have p := greedy n n (by omega)
  have first : carry n n 0 = true := by
    apply decide_eq_true
    change 0+1+n ≤ 2*n; omega
  have last : carry n n j = true := by
    have e := p.2.2 j
    rw [dead] at e
    cases t : carry n n j
    · rw [t] at e; simp at e; omega
    · rfl
  have jp : j ≠ 0 := by
    intro bad
    subst j
    have e := p.2.2 0
    rw [first,dead] at e
    simp [rumorSeq] at e; omega
  refine ⟨j+1+n,terms n (carry n n) (j+1),by omega,?_,descending _ _ _,member _ _ _,?_⟩
  · rw [terms,if_pos last,List.length_cons]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp
    exact Nat.succ_le_succ (atLeastOne n _ first t)
  · rw [evaluate,show j+1+n-n=j+1 by omega,Nat.mul_comm n]
    have := telescope p (j+1)
    rw [dead,Nat.add_zero] at this
    exact this

theorem one261 : Finite261 1 := by
  refine ⟨8,[8,6,3],by decide,by decide,?_,?_,by decide⟩
  · simp
  · simp

theorem finite_interval (B : Nat)
    (cert : ∀ n, 2 ≤ n → n ≤ B → ∃ k, rumorSeq 2 n n k = 0) :
    ∀ n, 0 < n → n ≤ B → Finite261 n := by
  intro n hn top
  by_cases h : n = 1
  · rw [h]; exact one261
  exact finite_of_stop n (by omega) (cert n (by omega) top)
end Weighted
#print axioms Weighted.finite_interval
namespace OddLayers
open OMA.S_oeis_a177356
theorem shiftOne (n x k : Nat) :
    rumorSeq 2 n x (k+1) = rumorSeq 2 (n+1) (2*x % (n+1)) k := by
  induction k with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ k ih =>
    rw [rumorSeq, ih, rumorSeq, show k+1+1+n = k+1+(n+1) by omega]

theorem normalize (t x : Nat) :
    (∃ k, rumorSeq 2 (2*t+1) x k = 0) ↔
    (∃ k, rumorSeq 2 (2*t+1) (x % (t+1)) k = 0) := by
  have eq : 2*x % (2*t+1+1) = 2*(x % (t+1)) % (2*t+1+1) := by
    rw [show 2*t+1+1 = 2*(t+1) by omega, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  constructor
  · rintro ⟨_|k,h⟩
    · change x = 0 at h
      exact ⟨0, by simp [rumorSeq,h]⟩
    · exact ⟨k+1, by rw [shiftOne, ← eq, ← shiftOne]; exact h⟩
  · rintro ⟨_|k,h⟩
    · change x % (t+1) = 0 at h
      exact ⟨1, by rw [shiftOne, eq, h]; simp [rumorSeq]⟩
    · exact ⟨k+1, by rw [shiftOne, eq, ← shiftOne]; exact h⟩

def Hit (t x : Nat) : Prop := ∃ k, rumorSeq 2 (2*t+1) x k = 0

def F (t x : Nat) := (4*(x % (t+1))) % (2*t+3) % (t+2)

theorem one (t x : Nat) : Hit t x ↔ Hit (t+1) (F t x) := by
  unfold Hit F
  rw [normalize t x, show t+2=t+1+1 by omega]
  rw [← normalize (t+1) (4*(x % (t+1)) % (2*t+3))]
  have hl : 2*(x % (t+1)) < 2*t+1+1 := by
    have := Nat.mod_lt x (show 0<t+1 by omega)
    omega
  have eq (k : Nat) : rumorSeq 2 (2*t+1) (x % (t+1)) (k+1+1) =
      rumorSeq 2 (2*(t+1)+1) (4*(x % (t+1)) % (2*t+3)) k := by
    rw [shiftOne, Nat.mod_eq_of_lt hl, shiftOne,
      show 2*t+1+1+1 = 2*(t+1)+1 by omega, show 2*(t+1)+1=2*t+3 by omega,
      show 2*(2*(x%(t+1))) = 4*(x%(t+1)) by omega]
  constructor
  · rintro ⟨_|k,h⟩
    · change x%(t+1) = 0 at h
      exact ⟨0, by simp [rumorSeq,h]⟩
    cases k with
    | zero =>
      rw [shiftOne, Nat.mod_eq_of_lt hl] at h
      change 2*(x%(t+1)) = 0 at h
      have hz : x%(t+1) = 0 := by omega
      exact ⟨0, by simp [rumorSeq,hz]⟩
    | succ k => exact ⟨k, by rw [← eq]; exact h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1+1, by rw [eq]; exact h⟩

def walk (t x : Nat) : Nat → Nat
  | 0 => x
  | d+1 => F (t+d) (walk t x d)

theorem transfer (t x d : Nat) : Hit t x ↔ Hit (t+d) (walk t x d) := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih => exact ih.trans (one _ _)

def Gap (t d y : Nat) : Prop :=
  (∃ r, r ≤ t+1 ∧ walk (t+1) r d = y) ∧
  (∀ s, s ≤ t → walk (t+1) (F t s) d ≠ y)

theorem reduced (start : Nat) (depth : Nat → Nat) :
    (∀ t, start ≤ t → ∀ x, Hit t x) ↔
    (∀ r, r ≤ start → Hit start r) ∧
    (∀ t, start ≤ t → ∀ y, Gap t (depth t) y → Hit (t+1+depth t) y) := by
  constructor
  · intro h
    exact ⟨fun r _ => h start (by omega) r, fun t ht y _ => h _ (by omega) y⟩
  rintro ⟨base, step⟩ t ht x
  induction t generalizing x with
  | zero =>
    have he : start = 0 := by omega
    subst start
    exact (normalize 0 x).mpr (base _ (by omega))
  | succ t ih =>
    apply (normalize (t+1) x).mpr
    let r := x % (t+1+1)
    have hr : r ≤ t+1 := Nat.lt_succ.mp (Nat.mod_lt x (by omega))
    by_cases a : start = t+1
    · subst start; exact base _ hr
    apply (transfer (t+1) r (depth t)).mpr
    by_cases p : ∃ s, s ≤ t ∧ walk (t+1) (F t s) (depth t) = walk (t+1) r (depth t)
    · obtain ⟨s,_,e⟩ := p
      rw [← e]
      exact (transfer _ _ _).mp ((one t s).mp (ih (by omega) s))
    · exact step t (by omega) _ ⟨⟨r,hr,rfl⟩, fun s hs e => p ⟨s,hs,e⟩⟩
end OddLayers
#print axioms OddLayers.reduced

namespace OddLayers
open OMA.S_oeis_a177356

-- A finite computation on one complete layer covers all earlier layers.
theorem frontier (top : Nat) (cert : ∀ r, r ≤ top → Hit top r)
    (n x : Nat) (hn : n ≤ 2*top+1) : ∃ k, rumorSeq 2 n x k = 0 := by
  have oddBelow (t y : Nat) (h : t ≤ top) : Hit t y := by
    apply (transfer t y (top-t)).mpr
    rw [show t+(top-t)=top by omega]
    apply (normalize top _).mpr
    exact cert _ (Nat.lt_succ.mp (Nat.mod_lt _ (by omega)))
  by_cases h : n % 2 = 1
  · rw [show n = 2*(n/2)+1 by omega]
    exact oddBelow _ _ (by omega)
  obtain ⟨k,hk⟩ := oddBelow (n/2) (2*x % (n+1)) (by omega)
  exact ⟨k+1, by rw [show 2*(n/2)+1 = n+1 by omega] at hk; rw [shiftOne]; exact hk⟩

theorem simultaneous (top d : Nat) (hc : ∀ r, r ≤ top → walk top r d = 0)
    (n x : Nat) (hn : n ≤ 2*top+1) : ∃ k, rumorSeq 2 n x k = 0 := by
  apply frontier top _ n x hn
  intro r hr
  apply (transfer top r d).mpr
  rw [hc r hr]
  exact ⟨0,rfl⟩

end OddLayers
#print axioms OddLayers.simultaneous

theorem frontier261 (top d : Nat)
    (hc : ∀ r, r ≤ top → OddLayers.walk top r d = 0) :
    ∀ n, 0 < n → n ≤ 2*top+1 → Weighted.Finite261 n :=
  Weighted.finite_interval _ (fun n _ hn => OddLayers.simultaneous top d hc n n hn)

theorem millionLayer
    (hc : ∀ r, r ≤ 1000000 → OddLayers.walk 1000000 r 723661078 = 0) :
    ∀ n, 0 < n → n ≤ 2000001 → Weighted.Finite261 n :=
  frontier261 1000000 723661078 hc

#print axioms millionLayer

theorem largeLayer
    (hc : ∀ r, r ≤ 50000000 → OddLayers.walk 50000000 r 674661078 = 0) :
    ∀ n, 0 < n → n ≤ 100000001 → Weighted.Finite261 n :=
  frontier261 50000000 674661078 hc
#print axioms largeLayer
