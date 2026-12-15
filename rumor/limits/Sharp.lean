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

theorem growFrom (f : Nat → Int) (L : Nat) (p : Int) (pos : p ≤ f 0)
    (h : ∀ j, j < L → 2*f j ≤ f (j+1)) : (2:Int)^L*p ≤ f L := by
  induction L with
  | zero => simp; exact pos
  | succ L ih =>
    have a := ih (fun j hj => h j (by omega))
    have b := h L (by omega)
    rw [Int.pow_succ,Int.mul_comm _ 2, Int.mul_assoc]; omega

theorem scaled (n x B L i : Nat) (hi : 0 < i) (li : n+i+L+1 ≤ B)
    (alive : 0 < rumorSeq 2 n x i)
    (q b : Int) (tr : Trace n x B L i q b) (big : 2*(B:Int)*B < (2:Int)^L*q) :
    ¬ q ∣ b := by
  intro dv
  obtain ⟨hq,qB,d,rfl,bd,sd⟩ := tr
  let z := fun k => (rumorSeq 2 n x (i+k):Int)
  have range (j : Nat) : 0 ≤ z j ∧ z j < (i: Int)+j+n := by
    unfold z
    have s : rumorSeq 2 n x (i+j) < i+j+n := by
      obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i+j ≠ 0 by omega)
      rw [e,rumorSeq]; exact Nat.mod_lt _ (by omega)
    omega
  have a := Int.mul_le_mul_of_nonneg_left (bd L (by omega)).1 (show 0 ≤ (B:Int) by omega)
  have c := Int.mul_le_mul_of_nonneg_left (bd L (by omega)).2 (show 0 ≤ (B:Int) by omega)
  rw [Int.mul_neg] at a
  rw [Int.mul_assoc] at big
  have bound := range L
  have st (j : Nat) : z (j+1) = 2*z j - ((i:Int)+j+1+n)*digit n x (i+j) := by
    unfold z; rw [← Nat.add_assoc,update n x (i+j) (by omega),Int.natCast_add]
  have bp := Int.mul_le_mul_of_nonneg_left qB (show 0 ≤ (B:Int) by omega)
  have mul (v : Int) (h : v ≤ B) : q*v ≤ B*q := by
    rw [Int.mul_comm]; exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq)
  have floor (v : Int) (h : 1 ≤ v) : q ≤ q*v := by
    have z := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hq)
    rw [Int.mul_one] at z; exact z
  by_cases neg : d 0 ≤ 0
  · have low := Int.mul_le_mul_of_nonneg_left neg (show 0 ≤ (B:Int) by omega)
    rw [Int.mul_zero] at low
    have ini := floor (z 0) (by simp [z];omega)
    have last := mul (z L) (by omega)
    have e := growFrom (fun k => q*z k - B*d k) L q (by simp only;omega) (by
      intro j hj
      simp only
      have h := mul ((i:Int)+j+1+n) (by omega)
      rw [st,sd j (by omega),Int.mul_sub (B:Int),Int.mul_left_comm (B:Int) 2,
        Int.mul_sub q, Int.mul_left_comm q 2]
      unfold digit; split <;> simp <;> omega)
    simp only at e; omega
  · have ge := Int.le_of_dvd (show d 0 > 0 by omega) dv
    have high := Int.mul_le_mul_of_nonneg_left ge (show 0 ≤ (B:Int) by omega)
    have init := range 0
    have ini := floor ((i:Int)+((0:Nat):Int)+n-z 0) (by omega)
    have last := mul ((i:Int)+L+n-z L) (by omega)
    have bpos := Int.mul_pos (show (B:Int)>0 by omega) hq
    have e := growFrom (fun k => q*((i:Int)+k+n-z k) + B*d k - B*q) L q (by simp only;omega) (by
      intro j hj
      simp only
      have h := mul ((i:Int)+j+n) (by omega)
      rw [st,sd j (by omega),Int.mul_sub (B:Int),Int.mul_left_comm (B:Int) 2,
        Int.mul_sub q, Int.mul_sub q,Int.mul_sub q,Int.mul_left_comm q 2]
      unfold digit
      split <;> simp only [Int.mul_zero,Int.mul_one,Int.natCast_add,Int.natCast_one,
        Int.mul_add,Int.mul_left_comm q 2] at * <;> omega)
    simp only at e; omega

-- Integer combinations of offsets at which the window comes back.
inductive Span (R : Nat → Prop) : Int → Prop where
  | offset (r : Nat) : R r → Span R r
  | add (u v : Int) : Span R u → Span R v → Span R (u+v)
  | scale (c u : Int) : Span R u → Span R (c*u)

def Return (n x B W i r : Nat) :=
  0 < r ∧ n+i+r+W+1 ≤ B ∧ Same n x W i (i+r)

theorem sameSlope {n x B W i : Nat} (big : 2*(B:Int)*B < (2:Int)^W)
    {p q a b : Int} (t : Trace n x B W i p a) (u : Trace n x B W i q b) :
    a*q = b*p := by
  obtain ⟨hp,bp,d,rfl,bd,sd⟩ := t
  obtain ⟨hq,bq,f,rfl,bf,sf⟩ := u
  exact cross n x B W i big p q d f hp bp hq bq (bd _ (by omega)) (bf _ (by omega))
    (fun j hj => sd j (by omega)) (fun j hj => sf j (by omega))

theorem oneLattice {n x B W i : Nat} (big : 2*(B:Int)*B < (2:Int)^W)
    (hi : 0 < i) {p a : Int} (t : Trace n x B W i p a)
    (r : Int) (u : Span (Return n x B W i) r) : p ∣ a*r := by
  induction u with
  | offset q h =>
    have s := sameSlope big t (pairTrace n x B W i q hi h.1 h.2.1 h.2.2)
    rw [s]
    exact Int.dvd_mul_left _ _
  | add j k _ _ hj hk =>
    rw [Int.mul_add]
    exact Int.dvd_add hj hk
  | scale c j _ hj =>
    obtain ⟨z,hz⟩ := hj
    refine ⟨c*z,?_⟩
    rw [Int.mul_left_comm a c j,hz,Int.mul_left_comm c p z]

theorem spanWitness (R : Nat → Prop) {r : Int} (s : Span R r) : ∃ p, R p := by
  induction s with
  | offset q h => exact ⟨q,h⟩
  | add _ _ _ _ h _ => exact h
  | scale _ _ _ h => exact h

theorem noDyadicSpan (n x B L i e : Nat) (big : 2*(B:Int)*B < (2:Int)^(e+L))
    (hi : 0 < i) (live : 0 < rumorSeq 2 n x (i+e))
    (p : Nat) (hp : Return n x B (e+L) i p) (enough : 2^e ≤ p) :
    ¬ Span (Return n x B (e+L) i) ((2:Int)^e) := by
  intro s
  have large := big
  have t := pairTrace n x B (e+L) i p hi hp.1 hp.2.1 hp.2.2
  have dv := oneLattice large hi t _ s
  obtain ⟨pp,pb,d,eq,bd,step⟩ := t
  rw [← eq] at dv
  have div (j : Nat) (hj : j ≤ e) : (p:Int) ∣ d j * 2^(e-j) := by
    induction j with
    | zero => exact dv
    | succ j ih =>
      let w := (2:Int)^(e-(j+1))
      have old := ih (by omega)
      rw [show e-j=e-(j+1)+1 by omega, Int.pow_succ] at old
      rw [step j (by omega),Int.sub_mul,show 2*d j*w = d j*(w*2) by ac_rfl]
      exact Int.dvd_sub old (by rw [Int.mul_assoc]; exact Int.dvd_mul_right _ _)
  have de := div e (by omega)
  rw [Nat.sub_self,Int.pow_zero,Int.mul_one] at de
  have tail : Trace n x B L (i+e) p (d e) := by
    refine ⟨pp,pb,fun k => d (e+k),rfl,?_,?_⟩
    · exact fun k hk => bd _ (by omega)
    · intro k hk
      simp only
      rw [← Nat.add_assoc, step (e+k) (by omega),Nat.add_assoc i e k]
  have lim := hp.2.1
  have room : 2*(B:Int)*B < (2:Int)^L*p := by
    have add : (2:Int)^(e+L) = (2:Int)^L * (2:Int)^e := by
      have h := congrArg (fun n : Nat => (n:Int)) (Nat.pow_add 2 L e)
      rw [Nat.add_comm e L]; simpa only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] using h
    rw [add] at large
    have e' := Int.ofNat_le.mpr enough
    simp only [Int.natCast_pow,Int.cast_ofNat_Int] at e'
    have h := Int.mul_le_mul_of_nonneg_left e' (show 0 ≤ (2:Int)^L by exact Int.pow_nonneg (by decide))
    omega
  exact scaled n x B L (i+e) (by omega) (by omega) live p _ tail room de

theorem noDyadicReturn (n x B L i e : Nat) (big : 2*(B:Int)*B < (2:Int)^(e+L))
    (hi : 0 < i) (live : 0 < rumorSeq 2 n x (i+e))
    (bound : n+i+2^e+(e+L)+1 ≤ B) :
    ¬ Same n x (e+L) i (i+2^e) := by
  intro same
  apply noDyadicSpan n x B L i e big hi live (2^e) ⟨Nat.pow_pos (by decide),bound,same⟩ (by omega)
  have h := Span.offset (R:=Return n x B (e+L) i) (2^e) ⟨Nat.pow_pos (by decide),bound,same⟩
  simp only [Int.natCast_pow,Int.cast_ofNat_Int] at h
  exact h
end Carry
#print axioms Carry.noDyadicSpan
#print axioms Carry.noDyadicReturn
