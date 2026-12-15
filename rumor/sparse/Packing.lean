import Free
namespace Sparse

theorem boxes {m n : Nat} (f : Nat → Nat) (b : ∀ i, i < m → f i < n)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have t := b m (by omega)
    let g := fun i => if f i = n-1 then f m else f i
    have s (i : Nat) (hi : i < m) : f i ≠ f m := fun e => by have := inj i m (by omega) (by omega) e; omega
    have small (i : Nat) (hi : i < m) : g i < n-1 := by
      have := b i (by omega)
      have := s i hi
      unfold g; split <;> omega
    have u := ih g small (by
      intro i j a c e
      have := s i a
      have := s j c
      apply inj i j (by omega) (by omega)
      unfold g at e; split at e <;> split at e <;> omega)
    omega

theorem cancelOdd {a : Nat} (odd : a%2=1) (s t k : Nat)
    (h : (s*a)%2^k=(t*a)%2^k) : s%2^k=t%2^k := by
  induction k generalizing s t with
  | zero => simp; omega
  | succ k ih =>
    have e := congrArg (· % 2) h
    simp only [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^(k+1) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)] at e
    rw [Nat.mul_mod s, Nat.mul_mod t,odd] at e
    simp at e
    have x : s=s%2+2*(s/2) := (Nat.mod_add_div _ _).symm
    have y : t=s%2+2*(t/2) := by rw [e,Nat.mod_add_div]
    have p := h
    rw [x,y,Nat.add_mul,Nat.add_mul, Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.pow_succ'] at p
    have rm (b c z N : Nat) (hp : 0<N) (he : (z+b)%N = (z+c)%N) : b%N=c%N := by
      have j := congrArg (fun x => (N-z%N+x)%N) he
      simp only [Nat.add_mod_mod,← Nat.add_assoc] at j
      have l : N-z%N+z = N*(1+z/N) := by
        have := Nat.mod_lt z hp
        have := Nat.mod_add_div z N
        rw [Nat.mul_add,Nat.mul_one]; omega
      rw [l, Nat.add_comm _ b,Nat.add_comm _ c,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at j
      exact j
    have q := rm _ _ _ _ (Nat.mul_pos (by decide) (Nat.two_pow_pos k)) p
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at q
    have u := ih (s/2) (t/2) (by omega)
    conv => lhs; arg 1; rw [x]
    conv => rhs; arg 1; rw [y]
    rw [Nat.pow_succ',Nat.add_mod,Nat.add_mod (s%2) (2*(t/2)),Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,u]

def code (w : Nat → Bool) : Nat → Nat
 | 0 => 0
 | j+1 => 2*code w j + if w (j+1) then 1 else 0

theorem coded (w : Nat → Bool) (k : Nat) : code w k < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih => rw [code,Nat.pow_succ']; split <;> omega

theorem decode (u v : Nat → Bool) (k : Nat) (e : code u k = code v k) :
    ∀ i, 0 < i → i ≤ k → u i = v i := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    rw [code,code] at e
    intro i p a
    by_cases b : i = k+1
    · subst i; cases hu : u (k+1) <;> cases hv : v (k+1) <;> simp [hu,hv] at e ⊢ <;> omega
    apply ih _ _ p (by omega)
    split at e <;> split at e <;> omega

theorem truncateV {M L k : Nat} {w : Nat → Bool} (v : Valid M w L) (le : k ≤ L) :
    Valid M w k := by
  induction L with
  | zero => rwa [show k=0 by omega]
  | succ j ih =>
    by_cases e : k=j+1
    · rwa [e]
    apply ih _ (by omega)
    unfold Valid at *
    have u := congrArg (· % 2^j) v
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show j ≤ j+1 by omega)),A,B] at u
    cases z : w j
    · simpa [z] using u
    simp only [z,if_true,Nat.mul_add,← Nat.add_assoc,Nat.add_mul_mod_self_right] at u
    exact u

theorem firstOne {M L : Nat} {w : Nat → Bool} (v : Valid M w L) (p : 0<L) :
    w 0 = true := by
  have h := truncateV v (show 1 ≤ L by omega)
  cases z : w 0 <;> simp [z,Valid,A,B] at h ⊢

theorem oddA (w : Nat → Bool) (h : w 0 = true) (k : Nat) (p : 0<k) :
    A w k % 2 = 1 := by
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j; simp [A,h]
    have dv : 2 ∣ 2^j := by simpa using Nat.pow_dvd_pow 2 (show 1≤j by omega)
    rw [A]; split
    · rw [Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp dv,Nat.add_zero,Nat.mod_mod]; exact ih (by omega)
    · rw [Nat.add_zero]; exact ih (by omega)

theorem recover {M N k : Nat} {u v : Nat → Bool} (p : 0<k)
    (a : Valid M u k) (b : Valid N v k) (same : ∀ i, i<k → u i=v i) :
    M%2^k=N%2^k := by
  have eq (j : Nat) (h : j ≤ k) : A u j=A v j ∧ B u j=B v j := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨e,f⟩ := ih (by omega)
      simp [A,B,e,f,same j h]
  have odd := oddA u (firstOne a p) k p
  unfold Valid at *
  rw [← (eq k (by omega)).1,← (eq k (by omega)).2] at b
  apply cancelOdd odd
  have e := congrArg (fun x => (x+(2^k-1))%2^k) (a.trans b.symm)
  have hp := Nat.two_pow_pos k
  simp only [Nat.mod_add_mod, Nat.add_comm 1, Nat.add_assoc,show 1+(2^k-1)=2^k by omega,Nat.add_mod_right] at e
  simpa only [show 2^k-1+1=2^k by omega,Nat.add_mod_right] using e

def fill (M q : Nat) (u : Nat → Bool) (i : Nat) :=
  if i < q then u i else M.testBit i

theorem unfill (h L M N : Nat) (u v : Nat → Bool)
    (ml : M<2^L) (nl : N<2^L) (a : depth h M ≤ L) (_b : depth h N ≤ L)
    (x : Valid M u (depth h M)) (y : Valid N v (depth h N))
    (eq : code (fill M (depth h M) u) (L-1) = code (fill N (depth h N) v) (L-1)) :
    M=N ∧ ∀ i, i<depth h M → u i=v i := by
  have pm : 0<depth h M := by unfold depth; have := Nat.two_pow_pos (d h); omega
  have pn : 0<depth h N := by unfold depth; have := Nat.two_pow_pos (d h); omega
  have bit (i : Nat) (li : i<L) : fill M (depth h M) u i = fill N (depth h N) v i := by
    by_cases z : i=0
    · subst i; simp [fill,pm,pn,firstOne x pm,firstOne y pn]
    exact decode _ _ _ eq i (by omega) (by omega)
  have same (i : Nat) (l : i<depth h M) (r : i<depth h N) : u i=v i := by
    simpa [fill,l,r] using bit i (by omega)
  have q : depth h M = depth h N := by
    by_cases z : d h=0
    · simp [depth,z]; omega
    have um : d h ≤ depth h M := by unfold depth; omega
    have un : d h ≤ depth h N := by unfold depth; omega
    have e := recover (by omega) (truncateV x um) (truncateV y un) (fun i hi => same i (by omega) (by omega))
    unfold depth; rw [e]
  have all := fun i (hi : i<depth h M) => same i hi (by omega)
  refine ⟨?_,all⟩
  have e := recover pm x (q.symm ▸ y : Valid N v (depth h M)) all
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < depth h M
  · have z := congrArg (fun j => Nat.testBit j i) e
    simpa [Nat.testBit_mod_two_pow,hi] using z
  by_cases p : i<L
  · simpa [fill,hi,← q] using bit i p
  have t := Nat.pow_le_pow_right (show 0<2 by decide) (show L≤i by omega)
  rw [Nat.testBit_lt_two_pow (show M<2^i by omega),Nat.testBit_lt_two_pow (show N<2^i by omega)]

def admitted (L M : Nat) := ∃ w, Valid M w L

theorem density (h L N : Nat) (long : 2^(d h+1)+d h ≤ L)
    (m : Nat → Nat) (small : ∀ i, i<N → m i<2^L)
    (nodup : ∀ i j, i<N → j<N → m i=m j → i=j)
    (ok : ∀ i, i<N → admitted L (m i)) : N*2^h ≤ 2^(L-1) := by
  classical
  have lim (M : Nat) : depth h M ≤ L := by
    have := Nat.mod_lt M (Nat.two_pow_pos (d h))
    unfold depth; rw [Nat.pow_succ] at long; omega
  let prop := fun (i : Nat) (F : (Fin h → Bool) → Nat → Bool) =>
    i<N → (∀ f, Valid (m i) (F f) (depth h (m i))) ∧
      ∀ f g, (∀ j, j<depth h (m i) → F f j = F g j) → f=g
  have ex (i : Nat) : ∃ F, prop i F := by
    by_cases e : i<N
    · obtain ⟨w,v⟩ := ok i e
      obtain ⟨F,p⟩ := free h (m i) w (truncateV v (lim _))
      exact ⟨F,fun _ => p⟩
    exact ⟨fun _ _ => false,fun t => False.elim (e t)⟩
  let F := fun i => Classical.choose (ex i)
  let idx := fun z : Nat => z/2^h
  let bits := fun (z : Nat) (j : Fin h) => z.testBit j.val
  let word := fun z => F (idx z) (bits z)
  let E := fun z => code (fill (m (idx z)) (depth h (m (idx z))) (word z)) (L-1)
  have ix (z : Nat) (t : z<N*2^h) : idx z<N := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr t
  apply boxes E (fun _ _ => coded _ _)
  intro s t a b e
  have p : prop (idx s) (F (idx s)) := Classical.choose_spec (ex _)
  have q : prop (idx t) (F (idx t)) := Classical.choose_spec (ex _)
  obtain ⟨same,eq⟩ := unfill h L _ _ _ _ (small _ (ix s a)) (small _ (ix t b))
    (lim _) (lim _) ((p (ix s a)).1 (bits s)) ((q (ix t b)).1 (bits t)) e
  have l := nodup _ _ (ix s a) (ix t b) same
  rw [← l] at eq
  have f := (p (ix s a)).2 _ _ eq
  have r : s%2^h=t%2^h := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases c : i<h
    · have y : s.testBit i=t.testBit i := congrFun f ⟨i,c⟩
      rw [y]
    simp [c]
  have y := Nat.mod_add_div s (2^h)
  unfold idx at l
  rw [l,r,Nat.mod_add_div] at y
  exact y.symm
end Sparse
#print axioms Sparse.density
