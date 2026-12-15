namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Carry
open OMA.S_oeis_a177356

-- A pigeonhole lemma with a strict interval.
theorem hole (p : Nat) (f : Nat → Int) (h : ∀ i, 0 < f i ∧ f i < (p : Int)) :
    ∃ i j : Nat, i < j ∧ j < p ∧ f i = f j := by
  induction p generalizing f with
  | zero => have := h 0; omega
  | succ p ih =>
    by_cases hit : ∃ i, i < p ∧ f i = f p
    · obtain ⟨i,hi,e⟩ := hit
      exact ⟨i,p,hi,by omega,e⟩
    have hp : 0 < p := by have := h p; omega
    let g := fun i : Nat => if f i < f p then f i else f i-1
    have bounds (i : Nat) (hi : i < p) : 0 < g i ∧ g i < (p:Int) := by
      have ne : f i ≠ f p := fun e => hit ⟨i,hi,e⟩
      have := h i
      have := h p
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,ub,e⟩ := ih (fun i => g (i%p)) (fun i => bounds _ (Nat.mod_lt _ hp))
    rw [Nat.mod_eq_of_lt (show i < p by omega), Nat.mod_eq_of_lt ub] at e
    have ni : f i ≠ f p := fun e => hit ⟨i,by omega,e⟩
    have nj : f j ≠ f p := fun e => hit ⟨j,by omega,e⟩
    refine ⟨i,j,lt,by omega,?_⟩
    unfold g at e
    split at e <;> split at e <;> omega

-- Compare length L+1 windows of the carry sequence.
def digit (n x i : Nat) : Int := if i+1+n ≤ 2*rumorSeq 2 n x i then 1 else 0
def Same (n x L i j : Nat) := ∀ k, k ≤ L → digit n x (i+k) = digit n x (j+k)

-- A finite integer recurrence that follows the bits of a given window.
def Trace (n x B L i : Nat) (p a : Int) :=
  0 < p ∧ p ≤ B ∧ ∃ d : Nat → Int, d 0 = a ∧
  (∀ k, k ≤ L+1 → -(B:Int) ≤ d k ∧ d k ≤ B) ∧
  ∀ k, k ≤ L → d (k+1) = 2*d k - p*digit n x (i+k)

def Phase (n x B L i : Nat) (p a : Int) :=
  ∃ q b, Trace n x B L i q b ∧ a*q = b*p

theorem growth (f : Nat → Int) (L : Nat) (pos : 0 < f 0)
    (h : ∀ j, j < L → 2*f j ≤ f (j+1)) : (2:Int)^L ≤ f L := by
  induction L with
  | zero => simp; omega
  | succ L ih =>
    have a := ih (fun j hj => h j (by omega))
    have b := h L (by omega)
    rw [Int.pow_succ]; omega

theorem update (n x j : Nat) (hj : 0 < j) :
    (rumorSeq 2 n x (j+1) : Int) =
    2*(rumorSeq 2 n x j : Int) - ((j:Int)+1+n)*digit n x j := by
  have small : rumorSeq 2 n x j < j+n := by
    cases j with
    | zero => omega
    | succ j => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  unfold digit
  rw [rumorSeq]
  split
  next h => rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega),Int.mul_one]; omega
  next h => rw [Nat.mod_eq_of_lt (by omega),Int.mul_zero]; omega

theorem pairTrace (n x B L i p : Nat) (hi : 0 < i) (hp : 0 < p)
    (bound : n+i+p+L+1 ≤ B) (eq : Same n x L i (i+p)) :
    Trace n x B L i p ((rumorSeq 2 n x (i+p):Int)-rumorSeq 2 n x i) := by
  refine ⟨by omega,by omega,fun k => (rumorSeq 2 n x (i+p+k):Int)-rumorSeq 2 n x (i+k),rfl,?_,?_⟩
  · have small (j : Nat) (pos : 0 < j) : rumorSeq 2 n x j < j+n := by
      cases j with
      | zero => omega
      | succ j => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
    intro k hk
    have a := small (i+p+k) (by omega)
    have b := small (i+k) (by omega)
    simp only; omega
  · intro k hk
    simp only
    rw [← Nat.add_assoc, ← Nat.add_assoc i k 1,update n x (i+p+k) (by omega),
      update n x (i+k) (by omega),← eq k hk]
    unfold digit; split <;> simp <;> omega

theorem cross (n x B L i : Nat) (big : 2*(B:Int)*B < (2:Int)^L)
    (p q : Int) (d e : Nat → Int)
    (hp : 0 < p) (pb : p ≤ B) (hq : 0 < q) (qb : q ≤ B)
    (hd : -(B:Int) ≤ d L ∧ d L ≤ B) (he : -(B:Int) ≤ e L ∧ e L ≤ B)
    (sd : ∀ k, k < L → d (k+1) = 2*d k - p*digit n x (i+k))
    (se : ∀ k, k < L → e (k+1) = 2*e k - q*digit n x (i+k)) :
    d 0*q = e 0*p := by
  let f := fun k => d k*q - e k*p
  have step (j : Nat) (hj : j < L) : f (j+1) = 2*f j := by
    unfold f
    rw [sd j hj,se j hj]
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc]
    rw [show p*(digit n x (i+j)*q) = q*(digit n x (i+j)*p) by ac_rfl]
    omega
  have lim (z r : Int) (both : -(B:Int) ≤ z ∧ z ≤ B) (rpos : 0 < r) (rb : r ≤ B) :
      -((B:Int)*B) ≤ z*r ∧ z*r ≤ (B:Int)*B := by
    have a := Int.mul_le_mul_of_nonneg_right both.1 (Int.le_of_lt rpos)
    have b := Int.mul_le_mul_of_nonneg_right both.2 (Int.le_of_lt rpos)
    have c := Int.mul_le_mul_of_nonneg_left rb (show 0 ≤ (B:Int) by omega)
    rw [Int.neg_mul] at a; omega
  have a := lim _ _ hd hq qb
  have b := lim _ _ he hp pb
  rw [Int.mul_assoc] at big
  by_cases h : f 0 > 0
  · have c := growth f L h (fun j hj => by rw [step j hj]; omega)
    unfold f at c; omega
  by_cases h' : f 0 < 0
  · have c := growth (fun j => -f j) L (by simp;omega) (by
      intro j hj; simp only; rw [step j hj];omega)
    simp only at c; unfold f at c; omega
  unfold f at h h'; omega

theorem strict (n x B L i : Nat) (big : 2*(B:Int)*B < (2:Int)^L)
    (hi : 0 < i) (li : n+i+L+1 ≤ B) (alive : 0 < rumorSeq 2 n x i)
    (q b : Int) (tr : Trace n x B L i q b) : 0 < b ∧ b < q := by
  obtain ⟨hq,_,d,rfl,bd,sd⟩ := tr
  let z := fun k => (rumorSeq 2 n x (i+k):Int)
  have range (j : Nat) : 0 ≤ z j ∧ z j < (i: Int)+j+n := by
    unfold z
    have s : rumorSeq 2 n x (i+j) < i+j+n := by
      obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i+j ≠ 0 by omega)
      rw [e,rumorSeq]; exact Nat.mod_lt _ (by omega)
    omega
  have bp : (B:Int) ≤ B*q := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ (B:Int) by omega)
    rw [Int.mul_one] at h; exact h
  have sq : (B:Int) ≤ (B:Int)*B := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (B:Int) by omega) (show 0 ≤ (B:Int) by omega)
    rw [Int.mul_one] at h; exact h
  have a := Int.mul_le_mul_of_nonneg_left (bd L (by omega)).1 (show 0 ≤ (B:Int) by omega)
  have c := Int.mul_le_mul_of_nonneg_left (bd L (by omega)).2 (show 0 ≤ (B:Int) by omega)
  rw [Int.mul_neg] at a
  rw [Int.mul_assoc] at big
  have bound := range L
  have st (j : Nat) : z (j+1) = 2*z j - ((i:Int)+j+1+n)*digit n x (i+j) := by
    unfold z; rw [← Nat.add_assoc,update n x (i+j) (by omega),Int.natCast_add]
  constructor
  · apply Int.lt_of_not_ge; intro neg
    have low := Int.mul_le_mul_of_nonneg_left neg (show 0 ≤ (B:Int) by omega)
    rw [Int.mul_zero] at low
    have e := growth (fun k => z k - B*d k) L (by simp [z];omega) (by
      intro j hj
      simp only
      rw [st,sd j (by omega),Int.mul_sub (B:Int),Int.mul_left_comm (B:Int) 2]
      unfold digit; split <;> simp <;> omega)
    simp only at e; omega
  · apply Int.lt_of_not_ge; intro ge
    have high := Int.mul_le_mul_of_nonneg_left ge (show 0 ≤ (B:Int) by omega)
    have init := range 0
    have e := growth (fun k => (i:Int)+k+n-z k + B*d k - B*q) L (by simp only;omega) (by
      intro j hj
      simp only
      rw [st,sd j (by omega),Int.mul_sub (B:Int),Int.mul_left_comm (B:Int) 2]
      unfold digit; split <;> simp <;> omega)
    simp only at e; omega

def Reused (n x B L i : Nat) := ∃ q b, Trace n x B L i q b

theorem phaseStep {n x B L i : Nat} (big : 2*(B:Int)*B < (2:Int)^L)
    (p a : Int) (phase : Phase n x B L i p a) (next : Reused n x B L (i+1)) :
    Phase n x B L (i+1) p (2*a - p*digit n x i) := by
  obtain ⟨q,b,⟨hq,qb,d,hd,bd,sd⟩,ratio⟩ := phase
  obtain ⟨r,c,t⟩ := next
  refine ⟨r,c,t,?_⟩
  obtain ⟨hr,rb,e,he,be,se⟩ := t
  have rel := cross n x B L (i+1) big q r (fun j => d (j+1)) e hq qb hr rb
    (bd _ (by omega)) (be _ (by omega))
    (by
      intro k hk; simp only
      rw [sd (k+1) (by omega),show i+(k+1) = i+1+k by omega])
    (fun k hk => se k (by omega))
  simp only [Nat.zero_add,he] at rel
  have eq : (2*a - p*digit n x i)*q = d 1*p := by
    have step := sd 0 (by omega)
    simp only [Nat.add_zero,hd] at step
    rw [step,Int.sub_mul,Int.sub_mul,Int.mul_assoc,ratio,← Int.mul_assoc]
    rw [show p*digit n x i*q = q*digit n x i*p by ac_rfl]
  apply Int.eq_of_mul_eq_mul_left (show q ≠ 0 by omega)
  calc
    _ = ((2*a-p*digit n x i)*q)*r := by ac_rfl
    _ = d 1*p*r := by rw [eq]
    _ = d 1*r*p := by ac_rfl
    _ = _ := by rw [rel]; ac_rfl

theorem phaseStrict {n x B L i : Nat} (big : 2*(B:Int)*B < (2:Int)^L)
    (hi : 0 < i) (li : n+i+L+1 ≤ B) (alive : 0 < rumorSeq 2 n x i)
    (p a : Int) (hp : 0 < p) (phase : Phase n x B L i p a) : 0 < a ∧ a < p := by
  obtain ⟨q,b,tr,ratio⟩ := phase
  obtain ⟨lo,up⟩ := strict n x B L i big hi li alive q b tr
  have hq := tr.1
  have h := Int.mul_pos lo hp
  have u := Int.mul_lt_mul_of_pos_right up hp
  rw [Int.mul_comm q p] at u
  constructor
  · apply Int.lt_of_not_ge; intro neg
    have z := Int.mul_le_mul_of_nonneg_right neg (Int.le_of_lt hq)
    rw [Int.zero_mul] at z; omega
  · apply Int.lt_of_not_ge; intro ge
    have z := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt hq)
    omega

def num (n x i p : Nat) (a : Int) : Nat → Int
  | 0 => a
  | j+1 => 2*num n x i p a j - p*digit n x (i+j)

-- A repeated window cannot lie inside a sufficiently long run of repeated windows.
theorem noLoop (n x B L : Nat) (big : 2*(B:Int)*B < (2:Int)^L)
    (i p : Nat) (hi : 0 < i) (hp : 0 < p)
    (room : n+i+p+L+L+1 ≤ B)
    (alive : ∀ j, j ≤ p+L → 0 < rumorSeq 2 n x (i+j))
    (run : ∀ j, j ≤ p+L → Reused n x B L (i+j))
    (eq : Same n x L i (i+p)) : False := by
  induction p using Nat.strongRecOn generalizing i with
  | ind p ih =>
    let a := (rumorSeq 2 n x (i+p):Int)-rumorSeq 2 n x i
    let d := num n x i p a
    have phase (j : Nat) (hj : j ≤ p+L) : Phase n x B L (i+j) p (d j) := by
      induction j with
      | zero => exact ⟨p,a,pairTrace n x B L i p hi hp (by omega) eq,rfl⟩
      | succ j hj' =>
        rw [← Nat.add_assoc]
        exact phaseStep big _ _ (hj' (by omega)) (run (j+1) hj)
    have bd (j : Nat) (hj : j ≤ p+L) : 0 < d j ∧ d j < (p:Int) :=
      phaseStrict big (by omega) (by omega) (alive j hj) p _ (by omega) (phase j hj)
    obtain ⟨u,v,lt,vp,duv⟩ := hole p (fun k => d (k%p)) (fun k => bd _ (by have := Nat.mod_lt k hp; omega))
    rw [Nat.mod_eq_of_lt (show u<p by omega),Nat.mod_eq_of_lt vp] at duv
    have sync (j k : Nat) (hj : j < p+L) (hk : k < p+L) (e : d j = d k) :
        digit n x (i+j) = digit n x (i+k) ∧ d (j+1) = d (k+1) := by
      have f (z : Nat) : d (z+1) = 2*d z - p*digit n x (i+z) := by unfold d; rw [num]
      have r := bd (j+1) (by omega)
      have s := bd (k+1) (by omega)
      rw [f j,e] at r ⊢
      rw [f k] at s ⊢
      have binary (m : Nat) : digit n x m = 0 ∨ digit n x m = 1 := by unfold digit; split <;> simp
      rcases binary (i+j) with h|h <;> rcases binary (i+k) with g|g <;> rw [h] at r ⊢ <;> rw [g] at s ⊢ <;> simp only [Int.mul_zero,Int.mul_one] at * <;> first | exact ⟨trivial,trivial⟩ | omega
    have agreeAt (k : Nat) (hk : k ≤ L) : d (u+k) = d (v+k) := by
      induction k with
      | zero => exact duv
      | succ k hh => exact (sync _ _ (by omega) (by omega) (hh (by omega))).2
    apply ih (v-u) (by omega) (i+u) (by omega) (by omega) (by omega)
    · intro j hj; rw [Nat.add_assoc]; exact alive _ (by omega)
    · intro j hj; rw [Nat.add_assoc]; exact run _ (by omega)
    · intro j hj
      rw [show i+u+(v-u) = i+v by omega,Nat.add_assoc,Nat.add_assoc i v j]
      exact (sync _ _ (by omega) (by omega) (agreeAt j hj)).1

theorem collision (K : Nat) (label : Nat → Nat) (bound : ∀ j, j ≤ K → label j < K) :
    ∃ u v, u < v ∧ v ≤ K ∧ label u = label v := by
  have h (j : Nat) : 0 < (label (j%(K+1)):Int)+1 ∧ (label (j%(K+1)):Int)+1 < ((K+1:Nat):Int) := by
    have := bound (j%(K+1)) (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
    omega
  obtain ⟨u,v,lt,le,e⟩ := hole (K+1) (fun j => (label (j%(K+1)):Int)+1) h
  rw [Nat.mod_eq_of_lt (show u<K+1 by omega), Nat.mod_eq_of_lt le] at e
  exact ⟨u,v,lt,by omega,by omega⟩

-- If carries on these starts have at most K different windows, label them
-- by 0,...,K-1. Any such assignment must fail while the orbit is live.
-- At most K labels remain, with fewer labels needed after each singleton.
def budget (L : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (k+1+L+1) + budget L k

theorem budget_pos (L K : Nat) : 0 < budget L K := by
  cases K <;> rw [budget] <;> omega

theorem budget_formula (L K : Nat) :
    2*budget L K = (K+1)*(K+2) + 2*K*L := by
  induction K with
  | zero => rw [budget]; simp
  | succ k ih =>
    rw [budget, Nat.succ_mul (k+1) (k+1+2), Nat.mul_succ (k+1) (k+2),
      Nat.mul_succ 2 k, Nat.add_mul (2*k) 2 L]
    omega

theorem triangle (n x B L K A : Nat)
    (big : 2*(B:Int)*B < (2:Int)^L) (start : 0 < A)
    (room : n+A+budget L K+L ≤ B)
    (live : ∀ i, A ≤ i → i < A+budget L K → 0 < rumorSeq 2 n x i)
    (label : Nat → Nat)
    (bound : ∀ i, A ≤ i → i < A+budget L K → label i < K)
    (valid : ∀ i j, A ≤ i → i < j → j < A+budget L K →
      label i = label j → Same n x L i j) : False := by
  induction K generalizing A label with
  | zero =>
    have := bound A (by omega) (by rw [budget]; omega)
    omega
  | succ k ih =>
    let W := k+1+L+1
    have pos := budget_pos L k
    rw [budget] at room live bound valid
    have pick : ∃ i, A ≤ i ∧ i < A+W ∧ ¬ Reused n x B L i := by
      obtain ⟨u,v,lt,le,e⟩ := collision (k+1) (fun j => label (A+j))
        (fun j hj => bound _ (by omega) (by omega))
      apply Classical.byContradiction
      intro bad
      apply noLoop n x B L big (A+u) (v-u) (by omega) (by omega) (by omega)
      · intro j hj; exact live _ (by omega) (by omega)
      · intro j hj
        apply Classical.byContradiction
        intro missing
        exact bad ⟨_,by omega,by unfold W; omega,missing⟩
      · rw [show A+u+(v-u) = A+v by omega]
        exact valid _ _ (by omega) (by omega) (by omega) e
    obtain ⟨s,hs,hs',unused⟩ := pick
    have w : W = k+1+L+1 := rfl
    have notSeen (j : Nat) (hj : A+W ≤ j) (endJ : j < A+W+budget L k) :
        label j ≠ label s := by
      intro h
      have same := valid s j hs (by omega) (by omega) h.symm
      have tr := pairTrace n x B L s (j-s) (by omega) (by omega) (by omega)
        (by rw [show s+(j-s)=j by omega]; exact same)
      exact unused ⟨_,_,tr⟩
    let shrink := fun i => if label i < label s then label i else label i-1
    apply ih (A+W) (by omega) (by omega) (fun j hj h => live j (by omega) (by omega)) shrink
    · intro i hi endI
      have a := notSeen i hi endI
      have b := bound i (by omega) (by omega)
      have c := bound s (by omega) (by omega)
      unfold shrink; split <;> omega
    · intro i j hi hij endJ e
      have a := notSeen i hi (by omega)
      have b := notSeen j (by omega) endJ
      apply valid i j (by omega) hij (by omega)
      unfold shrink at e
      split at e <;> split at e <;> omega

end Carry
#print axioms Carry.triangle
#print axioms Carry.budget_formula

namespace Carry
open OMA.S_oeis_a177356
theorem shorter (n x A d : Nat) (ha : 0 < A)
    (large : 12*(4*d+2) ≤ 2^d) (late : 12*(n+A) ≤ 2^d * 2^d)
    (live : ∀ i, A ≤ i → i < A+budget (4*d) (2^d) → 0 < rumorSeq 2 n x i)
    (label : Nat → Nat)
    (bound : ∀ i, A ≤ i → i < A+budget (4*d) (2^d) → label i < 2^d)
    (valid : ∀ i j, A ≤ i → i < j → j < A+budget (4*d) (2^d) →
      label i = label j → Same n x (4*d) i j) : False := by
  let K := 2^d
  let L := 4*d
  let B := n+A+budget L K+L
  have hK : 12*(L+2) ≤ K := large
  have hl : 12*(n+A) ≤ K*K := late
  have bs := budget_formula L K
  rw [Nat.succ_mul K (K+2),Nat.mul_add K K 2,Nat.mul_assoc 2 K L] at bs
  have h := Nat.mul_le_mul_left K hK
  rw [Nat.mul_left_comm K 12, Nat.mul_add K L 2] at h
  have hb : 3*B ≤ 2*(K*K) := by unfold B; omega
  have hb2 := Nat.mul_le_mul hb hb
  rw [show 3*B*(3*B) = 9*(B*B) by rw [show 9=3*3 by rfl];ac_rfl,
      show 2*(K*K)*(2*(K*K)) = 4*((K*K)*(K*K)) by rw [show 4=2*2 by rfl];ac_rfl] at hb2
  have e : (2:Nat)^(4*d) = (K*K)*(K*K) := by
    rw [show 4*d=(d+d)+(d+d) by omega, Nat.pow_add 2 (d+d), Nat.pow_add 2 d]
  have pos := Nat.pow_pos (n:=4*d) (show 0<2 by decide)
  have nbig : 2*B*B < (2:Nat)^(4*d) := by rw [Nat.mul_assoc,e]; omega
  have big : 2*(B:Int)*B < (2:Int)^(4*d) := by
    have t := Int.ofNat_lt.mpr nbig
    simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at t ⊢
    exact t
  exact triangle n x B (4*d) K A big ha (Nat.le_refl _) live label bound valid
end Carry
#print axioms Carry.shorter

namespace Carry
open OMA.S_oeis_a177356

-- The window starts at step one, regardless of where termination occurs.
def Fits (n x d : Nat) : Prop :=
  12*(4*d+2) ≤ 2^d ∧ 12*(n+1) ≤ 2^d * 2^d ∧
  ∃ label : Nat → Nat,
    (∀ i, 1 ≤ i → i < 1+budget (4*d) (2^d) → label i < 2^d) ∧
    (∀ i j, 1 ≤ i → i < j → j < 1+budget (4*d) (2^d) →
      label i = label j → Same n x (4*d) i j)

theorem roomy (d : Nat) (h : 9 ≤ d) : 12*(4*d+2) ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases s : d = 8
    · subst d; decide
    have := ih (by omega)
    rw [Nat.pow_succ]; omega

theorem eventuallyFits (n x k : Nat) (zero : rumorSeq 2 n x k = 0)
    (d : Nat) (hd : n+k+9 ≤ d) : Fits n x d := by
  have large := roomy d (by omega)
  have pos := Nat.pow_pos (n:=d) (show 0 < 2 by decide)
  have sq := Nat.le_mul_of_pos_left (2^d) pos
  refine ⟨large,by omega,fun i => if i < k then i else 0,?_,?_⟩
  · intro i _ _; simp only; split <;> omega
  · intro i j hi lt _ eq
    have late : k ≤ i := by
      simp only at eq; split at eq <;> split at eq <;> omega
    have stopped (m : Nat) (hm : k ≤ m) : digit n x m = 0 := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
      have gone (t : Nat) : rumorSeq 2 n x (k+t) = 0 := by
        induction t with
        | zero => exact zero
        | succ t ih => rw [← Nat.add_assoc,rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]
      unfold digit; rw [gone]; simp
    intro t _
    rw [stopped (i+t) (by omega),stopped (j+t) (by omega)]

theorem fitsIff (n x : Nat) :
    (∃ d, Fits n x d) ↔ ∃ k, rumorSeq 2 n x k = 0 := by
  constructor
  · rintro ⟨d,L,N,f,b,v⟩
    apply Classical.byContradiction
    intro live
    exact shorter n x 1 d (by decide) L N
      (fun i _ _ => Nat.pos_of_ne_zero (fun h => live ⟨i,h⟩)) f b v
  · rintro ⟨k,h⟩
    exact ⟨_, eventuallyFits n x k h (n+k+9) (by omega)⟩

end Carry
#print axioms Carry.fitsIff
