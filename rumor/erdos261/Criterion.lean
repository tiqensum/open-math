namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Positive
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

def r (n x : Nat) : Nat → Nat
 | 0 => x
 | k+1 => if k+1+n < 2*r n x k then 2*r n x k-(k+1+n) else 2*r n x k

def carry (n x k : Nat) := decide (k+1+n < 2*r n x k)

theorem bound (n x : Nat) (small : 0 < x ∧ x ≤ n+1) (k : Nat) :
    0 < r n x k ∧ r n x k ≤ k+n+1 := by
  induction k with
  | zero => simp [r,small]
  | succ k ih => rw [r]; split <;> omega

theorem sharp (n x : Nat) (small : 0 < x ∧ x ≤ n+1) (k : Nat) :
    r n x (k+1) ≤ k+1+n := by
  have := bound n x small k
  rw [r]; split <;> omega

theorem greedy (n x : Nat) (small : 0 < x ∧ x ≤ n+1) :
    Path n x (carry n x) (r n x) := by
  refine ⟨rfl, fun k => by have := bound n x small k; omega, ?_⟩
  intro k
  rw [r,carry]
  simp only [decide_eq_true_eq]
  split <;> omega

-- The Boolean orientation chooses the ordinary or complementary residual.
-- On a transition to 1, either next orientation is possible.
def orient (n x : Nat) (mask : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if r n x (k+1) = 1 then mask (k+1) else orient n x mask k

def value (n x : Nat) (mask : Nat → Bool) (k : Nat) :=
  if orient n x mask k then k+n+2-r n x k else r n x k

def word (n x : Nat) (mask : Nat → Bool) (k : Nat) :=
  if orient n x mask (k+1) then !(carry n x k) else carry n x k

theorem oriented (n x : Nat) (small : 0 < x ∧ x ≤ n+1) (mask : Nat → Bool) :
    Path n x (word n x mask) (value n x mask) := by
  refine ⟨by simp [value,orient,r],?_,?_⟩
  · intro k
    have := bound n x small k
    unfold value; split <;> omega
  intro k
  have b := bound n x small k
  have c := bound n x small (k+1)
  have s := (greedy n x small).2.2 k
  have can : orient n x mask (k+1) = orient n x mask k ∨ r n x (k+1) = 1 := by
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

theorem continuum (n x : Nat) (small : 0 < x ∧ x ≤ n+1)
    (t : Nat → Nat) (inj : ∀ i j, t i = t j → i = j)
    (pos : ∀ i, 0 < t i) (returns : ∀ i, r n x (t i) = 1) :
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
end Positive
#print axioms Positive.continuum

namespace Positive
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

def Interior (n i z : Nat) := 0 < z ∧ z < i+n+2

theorem tracks {n x : Nat} (small : 0 < x ∧ x ≤ n+1)
    {w : Nat → Bool} {s : Nat → Nat} (p : Path n x w s) (i : Nat) :
    s i = 0 ∨ s i = i+n+2 ∨ s i = r n x i ∨ s i = i+n+2-r n x i := by
  induction i with
  | zero => exact .inr (.inr (.inl p.1))
  | succ k ih =>
    have a := p.2.2 k
    have b := (greedy n x small).2.2 k
    have c := p.2.1 (k+1)
    have d := sharp n x small k
    have e := bound n x small k
    have f := bound n x small (k+1)
    cases h : w k <;> cases g : carry n x k <;>
      simp [h,g] at a b <;> omega

def Settled (n : Nat) (s : Nat → Nat) (k : Nat) :=
  ∀ i, k ≤ i → Interior n i (s i) → Interior n (i+1) (s (i+1))

theorem settled {n x : Nat} {w : Nat → Bool} {s : Nat → Nat}
    (p : Path n x w s) (D : Nat) : ∃ k, D ≤ k ∧ Settled n s k := by
  by_cases h : ∀ i, Interior n i (s i)
  · exact ⟨D,by omega,fun i _ _ => h (i+1)⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  have tail (i : Nat) (le : j ≤ i) : ¬ Interior n i (s i) := by
    induction i with
    | zero => have : j = 0 := by omega
              rwa [← this]
    | succ i ih =>
      by_cases e : j = i+1
      · rwa [← e]
      have g := ih (by omega)
      have a := p.2.2 i
      have b := p.2.1 i
      unfold Interior at *
      split at a <;> omega
  exact ⟨j+D,by omega,fun i hi h' => False.elim (tail i (by omega) h')⟩

theorem uniqueStep {n x : Nat} (small : 0 < x ∧ x ≤ n+1)
    {w v : Nat → Bool} {s t : Nat → Nat} (p : Path n x w s) (q : Path n x v t)
    {k i : Nat} (P : Settled n s k) (Q : Settled n t k) (le : k ≤ i)
    (rare : r n x (i+1) ≠ 1) (eq : s i = t i) : w i = v i ∧ s (i+1) = t (i+1) := by
  have a := p.2.2 i
  have b := q.2.2 i
  have c := (greedy n x small).2.2 i
  have d := p.2.1 (i+1)
  have e := q.2.1 (i+1)
  have f := sharp n x small i
  have g := bound n x small i
  have h := bound n x small (i+1)
  have j := tracks small p i
  have u := P i le
  have y := Q i le
  unfold Interior at u y
  cases A : w i <;> cases B : v i <;> cases C : carry n x i <;>
    simp [A,B,C] at a b c ⊢ <;> omega

def code (w : Nat → Bool) : Nat → Nat
  | 0 => 1
  | k+1 => 2*code w k + if w k then 1 else 0

theorem codePos (w : Nat → Bool) (k : Nat) : 0 < code w k := by
  induction k with
  | zero => simp [code]
  | succ k ih => rw [code]; omega

theorem decode {w v : Nat → Bool} {k j : Nat} (eq : code w k = code v j) :
    k = j ∧ ∀ i, i < k → w i = v i := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => have := codePos v j; simp only [code] at eq; omega
  | succ k ih =>
    cases j with
    | zero => have := codePos w k; simp only [code] at eq; omega
    | succ j =>
      simp only [code] at eq
      have e : code w k = code v j ∧ w k = v j := by
        cases a : w k <;> cases b : v j <;> simp [a,b] at eq ⊢ <;> omega
      obtain ⟨e1,e2⟩ := ih e.1
      subst j
      refine ⟨rfl,fun i hi => ?_⟩
      by_cases h : i = k
      · exact h ▸ e.2
      exact e2 i (by omega)

def Many (n x : Nat) :=
  ∃ F : (Nat → Bool) → Nat → Bool,
      (∀ f, Represents n x (F f)) ∧ (∀ f g, F f = F g → f = g)

theorem noInjection (id : (Nat → Bool) → Nat)
    (inj : ∀ f g, id f = id g → f = g) : False := by
  classical
  let diag := fun i => !(if h : ∃ f, id f = i then Classical.choose h i else false)
  have h : ∃ f, id f = id diag := ⟨diag,rfl⟩
  have e := inj _ _ (Classical.choose_spec h)
  have a : diag (id diag) = !(if t : ∃ f, id f = id diag then Classical.choose t (id diag) else false) := rfl
  rw [dif_pos h,e] at a
  cases b : diag (id diag) <;> simp [b] at a

theorem criterion (n x : Nat) (small : 0 < x ∧ x ≤ n+1) :
    Many n x ↔ ∀ D, ∃ i, D < i ∧ r n x i = 1 := by
  constructor
  · rintro ⟨F,rep,inj⟩ D
    apply Classical.byContradiction
    intro rare
    have hp (f : Nat → Bool) := (represents_iff n x (F f)).mp (rep f)
    let s := fun f => Classical.choose (hp f)
    have p (f : Nat → Bool) : Path n x (F f) (s f) := Classical.choose_spec (hp f)
    let K := fun f => Classical.choose (settled (p f) D)
    have pk (f : Nat → Bool) : D ≤ K f ∧ Settled n (s f) (K f) :=
      Classical.choose_spec (settled (p f) D)
    apply noInjection (fun f => code (F f) (K f))
    intro f g h
    obtain ⟨e,a⟩ := decode h
    have q := pk g
    rw [← e] at q
    have step (i : Nat) (eq : s f i = s g i) :
        F f i = F g i ∧ s f (i+1) = s g (i+1) := by
      by_cases le : K f ≤ i
      · exact uniqueStep small (p f) (p g) (pk f).2 q.2 le
          (fun t => rare ⟨i+1,by omega,t⟩) eq
      have b := a i (by omega)
      have c := (p f).2.2 i
      have d := (p g).2.2 i
      rw [b] at c
      exact ⟨b,by omega⟩
    apply inj
    funext i
    apply (step i ?_).1
    induction i with
    | zero => rw [(p f).1,(p g).1]
    | succ j ih => exact (step j ih).2
  · intro h
    obtain ⟨t,inj,pos,ret⟩ := indexed (fun i => r n x i = 1) h
    exact continuum n x small t inj pos ret

end Positive
#print axioms Positive.criterion

namespace Positive
def ManyInfinite (n x : Nat) :=
  ∃ F : (Nat → Bool) → Nat → Bool,
      (∀ f, Represents n x (F f)) ∧ (∀ f g, F f = F g → f = g) ∧
        ∀ f D, ∃ i, D < i ∧ F f i = true

theorem infiniteSupport {n x : Nat} {w : Nat → Bool} {s : Nat → Nat}
    (p : Path n x w s) (pos : ∀ i, 0 < s i) (D : Nat) :
    ∃ i, D < i ∧ w i = true := by
  apply Classical.byContradiction
  intro bad
  have grow (j : Nat) : 2*j+2 ≤ s (D+2+j) := by
    induction j with
    | zero =>
      have a := p.2.2 (D+1)
      have b := pos (D+1)
      rw [if_neg (fun h => bad ⟨_,by omega,h⟩)] at a
      change 2*0+2 ≤ s (D+1+1)
      omega
    | succ j ih =>
      have a := p.2.2 (D+2+j)
      rw [if_neg (fun h => bad ⟨_,by omega,h⟩)] at a
      change 2*(j+1)+2 ≤ s (D+2+j+1)
      omega
  have a := grow (D+n+4)
  have b := p.2.1 (D+2+(D+n+4))
  omega

theorem criterionInfinite (n x : Nat) (small : 0 < x ∧ x ≤ n+1) :
    ManyInfinite n x ↔ ∀ D, ∃ i, D < i ∧ r n x i = 1 := by
  constructor
  · rintro ⟨F,rep,inj,_⟩
    exact (criterion n x small).mp ⟨F,rep,inj⟩
  intro h
  obtain ⟨t,inj,pos,returns⟩ := indexed (fun i => r n x i = 1) h
  refine ⟨fun f => word n x (encode t f),fun f =>
    (represents_iff _ _ _).mpr ⟨_,oriented _ _ small _⟩,?_,?_⟩
  · intro f g e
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
  · intro f
    apply infiniteSupport (oriented n x small (encode t f))
    intro i
    have a := bound n x small i
    unfold value; split <;> omega
end Positive
#print axioms Positive.criterionInfinite

namespace Positive
-- Once two paths meet at the same absolute index, their return questions coincide.
theorem merge {n x m y i j : Nat} (align : i+n = j+m) (meet : r n x i = r m y j)
    (t : Nat) : r n x (i+t) = r m y (j+t) := by
  induction t with
  | zero => exact meet
  | succ t ih =>
    rw [Nat.add_succ,Nat.add_succ,r,r,ih,show i+t+1+n = j+t+1+m by omega]

theorem transport {n x m y i j : Nat} (align : i+n = j+m) (meet : r n x i = r m y j)
    (a : 0 < x ∧ x ≤ n+1) (b : 0 < y ∧ y ≤ m+1) :
    ManyInfinite n x ↔ ManyInfinite m y := by
  rw [criterionInfinite n x a,criterionInfinite m y b]
  constructor
  · intro h D
    obtain ⟨t,ht,e⟩ := h (D+i)
    refine ⟨j+(t-i),by omega,?_⟩
    rw [← merge align meet, Nat.add_sub_of_le (show i ≤ t by omega),e]
  · intro h D
    obtain ⟨t,ht,e⟩ := h (D+j)
    refine ⟨i+(t-j),by omega,?_⟩
    rw [merge align meet, Nat.add_sub_of_le (show j ≤ t by omega),e]
end Positive
#print axioms Positive.transport

namespace Positive
-- Two positive paths begun in reflected states are complementary until
-- the first meeting. At that meeting the next remainder is exactly one.
theorem mirror (m u v t : Nat) (sum : u+v=m+2) :
    r m u t = r m v t ∨ r m u t + r m v t = t+m+2 := by
  induction t with
  | zero => right; simpa [r] using sum
  | succ t ih =>
    rw [r,r]
    rcases ih with h|h
    · rw [h]; exact Or.inl rfl
    split <;> split <;> omega

theorem meet_iff (m u v t : Nat) (sum : u+v=m+2) :
    r m u t = r m v t ↔ ∃ j, j ≤ t ∧ r m u (j+1) = 1 := by
  induction t with
  | zero =>
    simp [r]
    split <;> omega
  | succ t ih =>
    have prior := mirror m u v t sum
    by_cases e : r m u t = r m v t
    · have h := ih.mp e
      obtain ⟨j,hj,one⟩ := h
      exact ⟨fun _ => ⟨j,by omega,one⟩,fun _ => by rw [r,r,e]⟩
    have s := prior.resolve_left e
    have mid : r m u (t+1) + r m v (t+1) = t+1+m+2 := by
      rw [r,r]; split <;> split <;> omega
    constructor
    · intro eq
      refine ⟨t+1,by omega,?_⟩
      rw [r]; split <;> omega
    · rintro ⟨j,hj,h⟩
      by_cases a : j ≤ t
      · exact False.elim (e (ih.mpr ⟨j,a,h⟩))
      rw [show j=t+1 by omega,r] at h
      split at h <;> omega

theorem allMirrors (n x : Nat) (small : 0 < x ∧ x ≤ n+1) :
    ManyInfinite n x ↔ ∀ D, ∃ t,
      r (D+n) (r n x D) t = r (D+n) (D+n+2-r n x D) t := by
  rw [criterionInfinite n x small]
  have ref (D : Nat) : r n x D + (D+n+2-r n x D) = D+n+2 := by
    have := bound n x small D; omega
  have link (D j : Nat) : r n x (D+j) = r (D+n) (r n x D) j :=
    by simpa using merge (n:=n) (m:=D+n) (x:=x) (y:=r n x D) (i:=D) (j:=0) (by omega) rfl j
  constructor
  · intro h D
    obtain ⟨i,hi,e⟩ := h D
    refine ⟨i-D-1,(meet_iff _ _ _ _ (ref D)).mpr ⟨i-D-1,by omega,?_⟩⟩
    rw [← link,show D+(i-D-1+1) = i by omega,e]
  · intro h D
    obtain ⟨t,e⟩ := h D
    obtain ⟨j,_,a⟩ := (meet_iff _ _ _ t (ref D)).mp e
    exact ⟨D+(j+1),by omega,by rw [link,a]⟩
end Positive
#print axioms Positive.allMirrors
