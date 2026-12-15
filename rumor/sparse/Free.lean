namespace Sparse

def d : Nat → Nat
  | 0 => 0
  | i+1 => d i + 2^(d i)

def depth (h M : Nat) := 2^(d h) + M % 2^(d h) + d h

def A (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => A w i + if w i then 2^i else 0

def B (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => B w i + if w i then i*2^i else 0

def Valid (M : Nat) (w : Nat → Bool) (q : Nat) :=
  (1+M*A w q)%2^q = B w q %2^q

theorem inc {i j : Nat} (lt : i < j) : d i < d j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [d]
    have p := Nat.two_pow_pos (d j)
    by_cases e : i=j
    · rw [e]; omega
    have := ih (by omega); omega

theorem mono {i j : Nat} (le : i ≤ j) : d i ≤ d j := by
  by_cases e : i=j
  · rw [e]; omega
  have := inc (i:=i) (j:=j) (by omega)
  omega

theorem gap {i j : Nat} (le : i ≤ j) : 2^(d i) ∣ d j - d i := by
  induction j with
  | zero => rw [show i=0 by omega, Nat.sub_self]; exact Nat.dvd_zero _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e,Nat.sub_self]; exact Nat.dvd_zero _
    have h : i ≤ j := by omega
    have m := mono h
    rw [d,show d j + 2^(d j) - d i = d j - d i + 2^(d j) by rw [Nat.add_comm (d j),Nat.add_sub_assoc m,Nat.add_comm]]
    exact Nat.dvd_add (ih h) (Nat.pow_dvd_pow 2 m)

def pos (h M : Nat) (j : Fin h) := depth h M - d (j.val+1)

theorem bounds (h M : Nat) (j : Fin h) :
    d h ≤ pos h M j ∧ pos h M j < depth h M ∧ pos h M j + d (j.val+1) = depth h M := by
  have p := mono (i:=j.val+1) (j:=h) j.isLt
  have b := inc (i:=0) (j:=j.val+1) (by omega)
  have g : d h < 2^(d h) := Nat.lt_two_pow_self
  unfold pos depth; omega

theorem distinct (h M : Nat) (j l : Fin h) (e : pos h M j = pos h M l) : j=l := by
  have u := bounds h M j
  have v := bounds h M l
  apply Fin.ext
  by_cases a : j.val+1 < l.val+1
  · have := inc a; omega
  by_cases b : l.val+1 < j.val+1
  · have := inc b; omega
  omega

theorem invisible (h M : Nat) (j : Fin h) :
    M*2^(pos h M j)%2^(depth h M) = (pos h M j)*2^(pos h M j)%2^(depth h M) := by
  let i := pos h M j
  let t := d (j.val+1)
  have u : t ≤ d h := mono j.isLt
  have a := bounds h M j
  have e : i = M % 2^(d h) + (2^(d h) + (d h - t)) := by
    unfold i pos depth; omega
  have g : 2^t ∣ 2^(d h) + (d h - t) :=
    Nat.dvd_add (Nat.pow_dvd_pow 2 u) (gap j.isLt)
  have eq : i % 2^t = M % 2^t := by
    rw [e,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp g,Nat.add_zero,Nat.mod_mod,
      Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 2 u)]
  change M*2^i%2^(depth h M) = i*2^i%2^(depth h M)
  rw [show depth h M = i+t by exact a.2.2.symm,Nat.pow_add,
    Nat.mul_comm M,Nat.mul_comm i,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,eq]

private theorem combine {a b c e k : Nat} (ab : a%k = b%k) (ce : c%k = e%k) :
    (a+c)%k = (b+e)%k := by
  rw [Nat.add_mod a,Nat.add_mod b,ab,ce]

private theorem cancel {a b c k : Nat} (p : 0 < k) (e : (a+c)%k=(b+c)%k) : a%k=b%k := by
  have h := combine e (show (k-c%k)%k=(k-c%k)%k from rfl)
  have g : (c+(k-c%k))%k = 0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt c p)),Nat.mod_self]
  rw [Nat.add_assoc,Nat.add_assoc b,← Nat.add_mod_mod a,← Nat.add_mod_mod b,g,
    Nat.add_zero,Nat.add_zero] at h
  exact h

private theorem changeBits {M q : Nat} {w u : Nat → Bool}
    (ok : ∀ i, u i = w i ∨ M*2^i%2^q=i*2^i%2^q)
    (v : Valid M w q) : Valid M u q := by
  have aux (t : Nat) : (M*A u t+B w t)%2^q = (M*A w t+B u t)%2^q := by
    induction t with
    | zero => simp [A,B]
    | succ t ih =>
      rw [A,A,B,B,Nat.mul_add,Nat.mul_add M (A w t),Nat.add_add_add_comm,
        Nat.add_add_add_comm (M*A w t)]
      apply combine ih
      rcases ok t with e|e
      · rw [e]
      · cases u t <;> cases w t <;> simp <;> first | exact e | exact e.symm
  have h := combine (show 1%2^q=1%2^q from rfl) (aux q)
  rw [← Nat.add_assoc,← Nat.add_assoc 1 (M*A w q)] at h
  apply cancel (c:=B w q) (Nat.two_pow_pos q)
  exact h.trans ((combine v (show B u q%2^q=B u q%2^q from rfl)).trans (by rw [Nat.add_comm (B w q)]))

theorem free (h M : Nat) (w : Nat → Bool) (v : Valid M w (depth h M)) :
    ∃ F : (Fin h → Bool) → Nat → Bool, (∀ f, Valid M (F f) (depth h M)) ∧
      ∀ f g, (∀ i, i < depth h M → F f i = F g i) → f=g := by
  classical
  let F := fun (f : Fin h → Bool) (i : Nat) =>
    if e : ∃ j, pos h M j = i then f (Classical.choose e) else w i
  refine ⟨F,fun f => changeBits ?_ v,?_⟩
  · intro i
    by_cases e : ∃ j, pos h M j = i
    · obtain ⟨j,rfl⟩ := e
      exact Or.inr (invisible h M j)
    · left; simp [F,e]
  · intro f g eq
    funext j
    have e : ∃ t, pos h M t = pos h M j := ⟨j,rfl⟩
    have u := eq _ (bounds h M j).2.1
    simpa only [F,dif_pos e,distinct h M _ j (Classical.choose_spec e)] using u
end Sparse
#print axioms Sparse.free
