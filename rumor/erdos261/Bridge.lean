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

theorem firstDiff (u v : Nat → Bool) (diff : u ≠ v) :
    ∃ k, u k ≠ v k ∧ ∀ j, j < k → u j = v j := by
  have existsDiff : ∃ k, u k ≠ v k := by
    apply Classical.byContradiction
    intro bad
    exact diff (funext fun k => Classical.byContradiction fun h => bad ⟨k,h⟩)
  obtain ⟨k,h⟩ := existsDiff
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j < k ∧ u j ≠ v j
    · obtain ⟨j,hj,ne⟩ := earlier
      exact ih j hj ne
    · exact ⟨k,h,fun j hj => Classical.byContradiction fun ne => earlier ⟨j,hj,ne⟩⟩

theorem forced (n x : Nat) (small : x ≤ n) (w : Nat → Bool)
    (h : Represents n x w) (diff : w ≠ carry n x) :
    ∃ k, (∀ j, j < k → w j = carry n x j) ∧ w k = false ∧
      carry n x k = true ∧ rumorSeq 2 n x (k+1) ≤ 2 := by
  obtain ⟨r,p⟩ := (represents_iff n x w).mp h
  obtain ⟨k,ne,same⟩ := firstDiff _ _ diff
  have agree (j : Nat) (hj : j ≤ k) : r j = rumorSeq 2 n x j := by
    induction j with
    | zero => exact p.1
    | succ j ih =>
      have a := p.2.2 j
      rw [same j hj,ih (by omega)] at a
      have b := (greedy n x small).2.2 j
      omega
  have a := p.2.2 k
  rw [agree k (by omega)] at a
  have b := (greedy n x small).2.2 k
  have c := p.2.1 (k+1)
  have d := bound n x small (k+1)
  have strict : rumorSeq 2 n x (k+1) < k+1+n := by
    rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  refine ⟨k,same,?_⟩
  cases u : w k <;> cases v : carry n x k <;> simp [u,v] at a b ne ⊢ <;> omega

-- Omit a greedy 1, then complement the greedy path for the remaining slack.
theorem branch (n x : Nat) (small : x ≤ n) (k : Nat)
    (bit : carry n x k = true) (tiny : rumorSeq 2 n x (k+1) ≤ 2) :
    ∃ w, Represents n x w ∧ w ≠ carry n x ∧
      (∀ j, j < k → w j = carry n x j) ∧ w k = false := by
  let m := k+1+n
  let y := 2-rumorSeq 2 n x (k+1)
  have ym : y ≤ m := by
    have c := bound n x small k
    have d := of_decide_eq_true bit
    unfold y m; omega
  let w := fun j => if j < k then carry n x j else if j = k then false
                    else !(carry m y (j-(k+1)))
  let r := fun j => if j ≤ k then rumorSeq 2 n x j else j+n+2-rumorSeq 2 m y (j-(k+1))
  have wk : w k = false := by simp [w]
  refine ⟨w,(represents_iff n x w).mpr ⟨r,?_,?_,?_⟩,?_,?_,wk⟩
  · simp [r,rumorSeq]
  · intro j
    have := bound n x small j
    unfold r; split <;> omega
  · intro j
    by_cases h : j < k
    · unfold r w
      rw [if_pos (show j+1 ≤ k by omega),if_pos h,if_pos (show j ≤ k by omega)]
      exact (greedy n x small).2.2 j
    by_cases e : j = k
    · subst j
      have g := (greedy n x small).2.2 k
      rw [if_pos bit] at g
      rw [wk]
      unfold r
      rw [if_neg (show ¬ k+1 ≤ k by omega),if_pos (Nat.le_refl k),Nat.sub_self, show rumorSeq 2 m y 0 = y by rfl]
      simp only [Bool.false_eq_true,↓reduceIte]; unfold y; omega
    let i := j-(k+1)
    have a := (greedy m y ym).2.2 i
    have b := bound m y ym i
    have c := bound m y ym (i+1)
    have rel : i+m = j+n := by unfold i m; omega
    unfold r w
    rw [if_neg (show ¬ j+1 ≤ k by omega),if_neg h,if_neg e,
        if_neg (show ¬ j ≤ k by omega), show j+1-(k+1) = i+1 by unfold i;omega]
    change j+1+n+2-rumorSeq 2 m y (i+1) + (if (!carry m y i) then j+1+n else 0) =
      2*(j+n+2-rumorSeq 2 m y i)
    cases t : carry m y i <;> simp [t] at a ⊢ <;> omega
  · intro e; rw [e,bit] at wk; contradiction
  · intro j h; exact if_pos h

theorem alternative_iff (n x : Nat) (small : x ≤ n) :
    (∃ w, Represents n x w ∧ w ≠ carry n x) ↔
    ∃ k, carry n x k = true ∧ rumorSeq 2 n x (k+1) ≤ 2 := by
  constructor
  · rintro ⟨w,h,diff⟩
    obtain ⟨k,_,_,u,v⟩ := forced n x small w h diff
    exact ⟨k,u,v⟩
  · rintro ⟨k,u,v⟩
    obtain ⟨w,h,diff,_⟩ := branch n x small k u v
    exact ⟨w,h,diff⟩
end Weighted
#print axioms Weighted.alternative_iff

namespace Weighted
open OMA.S_oeis_a177356

def Hit (n x : Nat) : Prop := ∃ k, rumorSeq 2 n x k = 0

theorem shift (n x k j : Nat) :
    rumorSeq 2 n x (k+j) = rumorSeq 2 (k+n) (rumorSeq 2 n x k) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq,show k+j+1+n=j+1+(k+n) by omega]

theorem oneToTwo (n : Nat) (h : 2 < n) (one : Hit (n-1) 1) : Hit n 2 := by
  obtain ⟨k,hk⟩ := one
  cases k with
  | zero => contradiction
  | succ k =>
    rw [Nat.add_comm k,shift] at hk
    have start : rumorSeq 2 (n-1) 1 1 = 2 := by
      rw [rumorSeq,rumorSeq,Nat.mod_eq_of_lt (by omega)]
    rw [start,show 1+(n-1)=n by omega] at hk
    exact ⟨k,hk⟩

theorem standard (n x : Nat) (small : x ≤ n) (pos : 0 < x) (hit : Hit n x) :
    ∃ w, Represents n x w ∧ w ≠ carry n x := by
  obtain ⟨k,zero⟩ := hit
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => change x = 0 at zero; omega
    | succ j =>
      by_cases e : rumorSeq 2 n x j = 0
      · exact ih j (by omega) e
      apply (alternative_iff n x small).mpr
      refine ⟨j,?_,by omega⟩
      have c := (greedy n x small).2.2 j
      cases b : carry n x j
      · rw [b] at c; simp at c; omega
      · rfl

-- Both obligations below together are equivalent to binary termination.
-- If the unit seeds stop, an alternative expansion suffices even when
-- it has infinitely many terms.
theorem splitTarget :
    (∀ n x : Nat, 0 < n → Hit n x) ↔
    (∀ n : Nat, 0 < n → Hit n 1) ∧
    (∀ n x : Nat, 2 ≤ n → 0 < x → x ≤ n →
      ∃ w, Represents n x w ∧ w ≠ carry n x) := by
  constructor
  · intro all
    exact ⟨fun n hn => all n 1 hn,
      fun n x hn hx sm => standard n x sm hx (all n x (by omega))⟩
  rintro ⟨unit,alt⟩ n x hn
  let z := rumorSeq 2 n x 1
  have sm : z ≤ 1+n := by unfold z; rw [rumorSeq]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
  by_cases e : z = 0
  · exact ⟨1,e⟩
  obtain ⟨k,_,r⟩ := (alternative_iff (1+n) z sm).mp (alt (1+n) z (by omega) (by omega) sm)
  have tiny : Hit (k+1+(1+n)) (rumorSeq 2 (1+n) z (k+1)) := by
    have cases3 : rumorSeq 2 (1+n) z (k+1) = 0 ∨ rumorSeq 2 (1+n) z (k+1) = 1 ∨
        rumorSeq 2 (1+n) z (k+1) = 2 := by omega
    rcases cases3 with t | t | t
    · exact ⟨0,t⟩
    · rw [t]; exact unit _ (by omega)
    · rw [t]; exact oneToTwo _ (by omega) (unit _ (by omega))
  obtain ⟨j,hj⟩ := tiny
  refine ⟨1+(k+1+j),?_⟩
  rw [shift,shift (1+n) _ (k+1) j]
  exact hj
end Weighted
#print axioms Weighted.splitTarget

namespace Weighted
open OMA.S_oeis_a177356

-- The Boolean orientation chooses the ordinary or complementary residual.
-- On a transition to 1, either next orientation is possible.
def orient (n x : Nat) (mask : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if rumorSeq 2 n x (k+1) = 1 then mask (k+1) else orient n x mask k

def value (n x : Nat) (mask : Nat → Bool) (k : Nat) :=
  if orient n x mask k then k+n+2-rumorSeq 2 n x k else rumorSeq 2 n x k

def word (n x : Nat) (mask : Nat → Bool) (k : Nat) :=
  if orient n x mask (k+1) then !(carry n x k) else carry n x k

theorem oriented (n x : Nat) (small : x ≤ n) (mask : Nat → Bool) :
    Path n x (word n x mask) (value n x mask) := by
  refine ⟨by simp [value,orient,rumorSeq],?_,?_⟩
  · intro k
    have := bound n x small k
    unfold value; split <;> omega
  intro k
  have b := bound n x small k
  have c := bound n x small (k+1)
  have s := (greedy n x small).2.2 k
  have can : orient n x mask (k+1) = orient n x mask k ∨ rumorSeq 2 n x (k+1) = 1 := by
    rw [orient]; split <;> simp_all
  unfold value word
  cases old : orient n x mask k <;> cases new : orient n x mask (k+1) <;>
    cases bit : carry n x k <;> simp [old,new,bit] at s can ⊢ <;> omega

noncomputable def encode (t : Nat → Nat) (f : Nat → Bool) (k : Nat) : Bool := by
  classical
  exact decide (∃ i, t i = k ∧ f i = true)

theorem encoded (t : Nat → Nat) (inj : ∀ i j, t i = t j → i = j) (f : Nat → Bool) (i : Nat) :
    encode t f (t i) = f i := by
  classical
  unfold encode
  cases h : f i
  · apply decide_eq_false
    rintro ⟨j,e,v⟩
    rw [inj j i e,h] at v; contradiction
  · exact decide_eq_true ⟨i,rfl,h⟩

theorem continuum (n x : Nat) (small : x ≤ n)
    (t : Nat → Nat) (inj : ∀ i j, t i = t j → i = j)
    (pos : ∀ i, 0 < t i) (returns : ∀ i, rumorSeq 2 n x (t i) = 1) :
    ∃ F : (Nat → Bool) → Nat → Bool,
      (∀ f, Represents n x (F f)) ∧ (∀ f g, F f = F g → f = g) := by
  refine ⟨fun f => word n x (encode t f),fun f =>
    (represents_iff _ _ _).mpr ⟨_,oriented _ _ small _⟩,?_⟩
  intro f g e
  funext i
  have a := telescope (oriented n x small (encode t f)) (t i)
  have b := telescope (oriented n x small (encode t g)) (t i)
  change word n x (encode t f) = word n x (encode t g) at e
  rw [e] at a
  have h : value n x (encode t f) (t i) = value n x (encode t g) (t i) := by omega
  have eq (u : Nat → Bool) : orient n x (encode t u) (t i) = u i := by
    have ht := returns i
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos i))
    rw [hj] at ht ⊢
    rw [orient,if_pos ht]; change encode t u j.succ = u i; rw [← hj,encoded t inj]
  have hi := pos i
  unfold value at h
  rw [eq,eq,returns] at h
  cases a' : f i <;> cases b' : g i <;> simp [a',b'] at h ⊢ <;> omega
end Weighted
#print axioms Weighted.continuum

namespace Weighted
open OMA.S_oeis_a177356

theorem indexed (P : Nat → Prop) (often : ∀ k, ∃ i, k < i ∧ P i) :
    ∃ t : Nat → Nat, (∀ i j, t i = t j → i = j) ∧ (∀ i, 0 < t i) ∧ (∀ i, P (t i)) := by
  let t := Nat.rec (motive := fun _ => Nat) (Classical.choose (often 0))
    (fun _ prev => Classical.choose (often prev))
  have step (i : Nat) : t i < t (i+1) ∧ P (t (i+1)) := Classical.choose_spec (often (t i))
  have inc (i j : Nat) (lt : i < j) : t i < t j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := (step j).1
      by_cases eq : i = j
      · rw [eq]; exact h
      exact Nat.lt_trans (ih (by omega)) h
  have h0 : 0 < t 0 ∧ P (t 0) := Classical.choose_spec (often 0)
  refine ⟨t,?_,?_,?_⟩
  · intro i j e
    by_cases ij : i < j
    · exact False.elim (Nat.ne_of_lt (inc i j ij) e)
    by_cases ji : j < i
    · exact False.elim (Nat.ne_of_lt (inc j i ji) e.symm)
    omega
  · intro i; cases i with
    | zero => exact h0.1
    | succ i => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (step i).1
  · intro i; cases i with
    | zero => exact h0.2
    | succ i => exact (step i).2

theorem survivorCases (n x : Nat) (small : x ≤ n) (live : ¬ Hit n x) :
    (∃ F : (Nat → Bool) → Nat → Bool,
       (∀ f, Represents n x (F f)) ∧ (∀ f g, F f = F g → f = g)) ∨
    (∀ k, ∃ m, k < m ∧ ¬ Hit m 1 ∧
       ∃ j, ∀ i, j < i → rumorSeq 2 m 1 i ≠ 1) ∨
    (∃ m y, 0 < y ∧ y ≤ m ∧ ¬ Hit m y ∧
       ∀ w, Represents m y w → w = carry m y) := by
  let z := rumorSeq 2 n x
  by_cases often : ∀ k, ∃ i, k < i ∧ z i = 1
  · obtain ⟨t,a,b,c⟩ := indexed (fun i => z i = 1) often
    exact Or.inl (continuum n x small t a b c)
  have absent (u : Nat) (h : ¬ ∀ k, ∃ i, k < i ∧ z i = u) :
      ∃ k, ∀ i, k < i → z i ≠ u := by
    apply Classical.byContradiction; intro bad
    apply h
    intro k
    apply Classical.byContradiction; intro none
    exact bad ⟨k,fun i hi e => none ⟨i,hi,e⟩⟩
  obtain ⟨a,ha⟩ := absent 1 often
  have tail (k : Nat) : ¬ Hit (k+n) (z k) := by
    rintro ⟨j,h⟩; exact live ⟨k+j,by rw [shift];exact h⟩
  right
  by_cases two : ∀ k, ∃ i, k < i ∧ z i = 2
  · left
    intro k
    obtain ⟨i,hi,e⟩ := two (a+k+2)
    have h := tail i
    rw [e] at h
    refine ⟨i+n-1,by omega,fun hit => h (oneToTwo _ (by omega) hit),0,?_⟩
    intro j hj
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have f : rumorSeq 2 (i+n-1) 1 1 = 2 := by
      rw [rumorSeq,rumorSeq,Nat.mod_eq_of_lt (by omega)]
    rw [hv, Nat.succ_eq_add_one,Nat.add_comm v,shift,f,show 1+(i+n-1)=i+n by omega]
    have alt := ha (i+v) (by omega)
    unfold z at alt
    rw [shift] at alt
    change rumorSeq 2 (i+n) (z i) v ≠ 1 at alt
    rw [e] at alt
    exact alt
  right
  obtain ⟨b,hb⟩ := absent 2 two
  let k := a+b+1
  have pos (i : Nat) : 0 < z i := Nat.pos_of_ne_zero (fun e => live ⟨i,e⟩)
  refine ⟨k+n,z k,pos k,bound n x small k,tail k,?_⟩
  intro w hw
  apply Classical.byContradiction; intro ne
  obtain ⟨j,_,_,_,u⟩ := forced _ _ (bound n x small k) w hw ne
  rw [← shift] at u
  have t : z (k+(j+1)) ≤ 2 := u
  have f := ha (k+(j+1)) (by unfold k; omega)
  have g := hb (k+(j+1)) (by unfold k; omega)
  have s := pos (k+(j+1))
  omega
end Weighted
#print axioms Weighted.survivorCases

namespace Weighted
open OMA.S_oeis_a177356

-- A finite representation is a legal choice of bits with a residual
-- that vanishes at some finite time. The path equation then forces
-- all subsequent bits and residuals to be zero.
def FiniteTail (n x : Nat) : Prop :=
  ∃ w r, Path n x w r ∧ ∃ t, r t = 0

theorem finiteCarry (n x : Nat) (small : x ≤ n) (h : Hit n x) : FiniteTail n x :=
  ⟨carry n x, rumorSeq 2 n x, greedy n x small, h⟩

theorem finiteForcesOne (n x : Nat) (small : x ≤ n) (live : ¬ Hit n x)
    (fin : FiniteTail n x) :
    ∃ k, carry n x k = true ∧ rumorSeq 2 n x (k+1) = 1 := by
  obtain ⟨w,r,p,t,dead⟩ := fin
  have diff : w ≠ carry n x := by
    intro h
    have f := telescope p t
    rw [h] at f
    have g := telescope (greedy n x small) t
    exact live ⟨t,by omega⟩
  obtain ⟨k,init,skip,bit,tiny⟩ := forced n x small w ((represents_iff n x w).mpr ⟨r,p⟩) diff
  refine ⟨k,bit,?_⟩
  have nz (j : Nat) : rumorSeq 2 n x j ≠ 0 := fun e => live ⟨j,e⟩
  have agree (j : Nat) (hj : j ≤ k) : r j = rumorSeq 2 n x j := by
    induction j with
    | zero => exact p.1
    | succ j ih =>
      have a := p.2.2 j
      rw [init j hj,ih (by omega)] at a
      have b := (greedy n x small).2.2 j
      omega
  have later : k < t := Nat.lt_of_not_ge (fun h => nz t ((agree t h).symm.trans dead))
  by_cases e : rumorSeq 2 n x (k+1) = 2
  · have maxed : r (k+1) = k+1+n+2 := by
      have a := p.2.2 k
      rw [agree k (by omega),skip] at a
      have b := (greedy n x small).2.2 k
      rw [bit,e] at b
      simp at a b
      omega
    have full (u : Nat) : r (k+1+u) = k+1+u+n+2 := by
      induction u with
      | zero => exact maxed
      | succ u ih =>
        rw [← Nat.add_assoc]
        have a := p.2.2 (k+1+u)
        have b := p.2.1 (k+1+u+1)
        split at a <;> omega
    have b := full (t-(k+1))
    rw [show k+1+(t-(k+1))=t by omega] at b
    omega
  · have := nz (k+1)
    omega

theorem obstruction (n x : Nat) (small : x ≤ n) (live : ¬ Hit n x) :
    (∃ F : (Nat → Bool) → Nat → Bool,
       (∀ f, Represents n x (F f)) ∧ (∀ f g, F f = F g → f = g)) ∨
    (∃ K, ∀ k, K ≤ k → ¬ FiniteTail (k+n) (rumorSeq 2 n x k)) := by
  by_cases often : ∀ k, ∃ i, k < i ∧ rumorSeq 2 n x i = 1
  · obtain ⟨t,a,b,c⟩ := indexed (fun i => rumorSeq 2 n x i = 1) often
    exact Or.inl (continuum n x small t a b c)
  right
  have aux : ∃ K, ∀ i, K < i → rumorSeq 2 n x i ≠ 1 := by
    apply Classical.byContradiction
    intro bad
    apply often
    intro k
    apply Classical.byContradiction
    intro missing
    exact bad ⟨k,fun i hi e => missing ⟨i,hi,e⟩⟩
  obtain ⟨K,h⟩ := aux
  refine ⟨K,?_⟩
  intro k hk fin
  have cont : ¬ Hit (k+n) (rumorSeq 2 n x k) := by
    rintro ⟨j,hj⟩
    exact live ⟨k+j,by rw [shift]; exact hj⟩
  obtain ⟨j,_,e⟩ := finiteForcesOne _ _ (bound n x small k) cont fin
  rw [← shift] at e
  exact h _ (by omega) e
end Weighted
#print axioms Weighted.finiteForcesOne
#print axioms Weighted.obstruction

namespace Weighted
open OMA.S_oeis_a177356

-- A carry into 2 here must actually subtract the modulus.
-- Merely doubling 1 to 2 does not qualify.
def Pair (n x : Nat) := ∃ a b, a < b ∧ carry n x a = true ∧
    rumorSeq 2 n x (a+1) = 1 ∧ carry n x b = true ∧ rumorSeq 2 n x (b+1) = 2

theorem finitePair (n x : Nat) (small : x ≤ n) (live : ¬ Hit n x)
    (fin : FiniteTail n x) : Pair n x := by
  obtain ⟨w,r,p,t,dead⟩ := fin
  apply Classical.byContradiction
  intro no
  have nz (j : Nat) : rumorSeq 2 n x j ≠ 0 := fun e => live ⟨j,e⟩
  let seen := fun j => ∃ i, i < j ∧ carry n x i = true ∧ rumorSeq 2 n x (i+1) = 1
  have invariant (j : Nat) : r j = rumorSeq 2 n x j ∨ r j = j+n+2 ∨
      (r j + rumorSeq 2 n x j = j+n+2 ∧ seen j) := by
    induction j with
    | zero => exact Or.inl p.1
    | succ j ih =>
      have a := p.2.2 j
      have d := p.2.1 (j+1)
      have g := (greedy n x small).2.2 j
      have v := nz (j+1)
      have h : rumorSeq 2 n x (j+1) < j+1+n := by
        rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
      rcases ih with e|e|⟨e,u⟩
      · by_cases tiny : carry n x j = true ∧ rumorSeq 2 n x (j+1) = 1
        · have s : seen (j+1) := ⟨j,by omega,tiny⟩
          simp only [tiny.1,↓reduceIte,s,and_true] at g ⊢
          split at a <;> omega
        ·
          cases c : carry n x j <;> simp [c] at tiny g <;> split at a <;> omega
      · right; left; split at a <;> omega
      · obtain ⟨i,lt,bit,one⟩ := u
        have s : seen (j+1) := ⟨i,by omega,bit,one⟩
        have exc : carry n x j = true → rumorSeq 2 n x (j+1) ≠ 2 :=
          fun c t => no ⟨i,j,lt,bit,one,c,t⟩
        simp only [s,and_true]
        cases c : carry n x j <;> simp [c] at exc g <;> split at a <;> omega
  have b := bound n x small t
  have z := nz t
  have := invariant t
  omega

theorem pairFinite (n x : Nat) (small : x ≤ n) (pair : Pair n x) : FiniteTail n x := by
  obtain ⟨a,b,lt,ca,one,cb,two⟩ := pair
  let z := rumorSeq 2 n x
  let w := fun j => if j < a then carry n x j else if j = a then false
       else if j < b then !(carry n x j) else decide (j = b)
  let r := fun j => if j ≤ a then z j else if j ≤ b then j+n+2-z j else 0
  refine ⟨w,r,⟨?_,?_,?_⟩,b+1,?_⟩
  · simp [r,z,rumorSeq]
  · intro j
    have h : z j ≤ j+n := bound n x small j
    unfold r; split; · omega
    split <;> omega
  · intro j
    have g := (greedy n x small).2.2 j
    have h := bound n x small j
    have u := bound n x small (j+1)
    unfold r w z
    by_cases e : j < a
    · rw [if_pos e,if_pos (show j+1 ≤ a by omega),if_pos (show j ≤ a by omega)]
      exact g
    by_cases f : j = a
    · subst j
      simp [ca,one,show ¬ a+1 ≤ a by omega,show a+1 ≤ b by omega] at g ⊢
      omega
    by_cases d : j < b
    · simp only [if_neg e,if_neg f,if_pos d,if_neg (show ¬ j+1 ≤ a by omega),
        if_neg (show ¬ j ≤ a by omega),if_pos (show j+1 ≤ b by omega),if_pos (show j ≤ b by omega)]
      cases c : carry n x j <;> simp [c] at g ⊢ <;> omega
    by_cases m : j = b
    · subst j
      simp [cb,two,show ¬ b+1 ≤ b by omega,e,f,show ¬ b ≤ a by omega,show ¬ b+1 ≤ a by omega] at g ⊢
      omega
    simp [e,f,d,m,show ¬ j ≤ a by omega,show ¬ j+1 ≤ a by omega,
      show ¬ j ≤ b by omega,show ¬ j+1 ≤ b by omega]
  · simp [r,show ¬ b+1 ≤ b by omega,show ¬ b+1 ≤ a by omega]

theorem finite_iff (n x : Nat) (small : x ≤ n) :
    FiniteTail n x ↔ Hit n x ∨ Pair n x := by
  constructor
  · intro f
    by_cases h : Hit n x
    · exact Or.inl h
    · exact Or.inr (finitePair n x small h f)
  · intro h; exact Or.elim h (finiteCarry n x small) (pairFinite n x small)
end Weighted
#print axioms Weighted.finite_iff
