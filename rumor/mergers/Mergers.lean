namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356
namespace BinaryIsolation
open OMA.S_oeis_a177356

theorem shift (x k n d : Nat) :
    rumorSeq 2 n x (k+d) = rumorSeq 2 (n+k) (rumorSeq 2 n x k) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq, show k+d+1+n = d+1+(n+k) by omega]

theorem fold (t x k : Nat) :
    rumorSeq 2 (2*t+1) x (k+1) =
    rumorSeq 2 (2*t+1) (x % (t+1)) (k+1) := by
  induction k with
  | zero =>
    simp only [rumorSeq]
    rw [show 0+1+(2*t+1) = 2*(t+1) by omega, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  | succ k ih => rw [rumorSeq, ih, ← rumorSeq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem prior : ∀ y : Fin 47, rumorSeq 2 93 y.val 226 ≠ 160 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem same : ∀ y : Fin 48, rumorSeq 2 95 y.val 224 = 160 → y.val = 7 := by decide +kernel

set_option maxRecDepth 4000 in
theorem penultimate : rumorSeq 2 95 7 224 = 160 := by decide +kernel

theorem death : rumorSeq 2 95 7 225 = 0 := by
  rw [show 225 = 224+1 by rfl, rumorSeq, penultimate]

theorem survives (k : Nat) (hk : k < 225) : rumorSeq 2 95 7 k ≠ 0 := by
  intro h
  have hz (d : Nat) : rumorSeq 2 95 7 (k+d) = 0 := by
    induction d with
    | zero => exact h
    | succ d ih => rw [← Nat.add_assoc, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
  have bad := hz (224-k)
  rw [show k+(224-k)=224 by omega, penultimate] at bad
  contradiction

theorem isolated (n y k j : Nat) (hn : n ≤ 93 ∨ n = 95)
    (aligned : n+j = 95+k) (early : k < 225)
    (meet : rumorSeq 2 n y j = rumorSeq 2 95 7 k) :
    n = 95 ∧ y % 48 = 7 := by
  have eq : rumorSeq 2 n y (319-n) = 160 := by
    rw [show 319-n=j+(224-k) by omega, shift, meet, aligned, ← shift,
        show k+(224-k)=224 by omega, penultimate]
  rcases hn with h|h
  · let x := rumorSeq 2 n y (93-n)
    have a : rumorSeq 2 93 x 226 = 160 := by
      rw [show 319-n=(93-n)+226 by omega, shift, show n+(93-n)=93 by omega] at eq
      exact eq
    rw [fold 46 x 225] at a
    exact False.elim (prior ⟨x%47, Nat.mod_lt _ (by decide)⟩ a)
  · subst n
    change rumorSeq 2 95 y 224 = 160 at eq
    rw [fold 47 y 223] at eq
    exact ⟨rfl,same ⟨y%48,Nat.mod_lt _ (by decide)⟩ eq⟩

-- Both filters in the published odd-layer residual target hold at t=47, r=7.
set_option maxRecDepth 4096 in
theorem residual :
    (47 % 4 = 3 ∧ 2 ≤ 7 % 4) ∧
    (∀ s, s < 47 → rumorSeq 2 95 7 129 ≠
        rumorSeq 2 95 (4*s % 95 % 48) 129) ∧
    (∀ y, y < 7 → rumorSeq 2 95 7 129 ≠ rumorSeq 2 95 y 129) := by
  refine ⟨by decide,?_,?_⟩
  · intro s hs eq
    have pair : rumorSeq 2 93 s 2 = 4*s % 95 := by
      simp only [rumorSeq]
      rw [Nat.mod_eq_of_lt (show 2*s < 0+1+93 by omega),show 2*(2*s) = 4*s by omega]
    have meet : rumorSeq 2 93 s 131 = rumorSeq 2 95 7 129 := by
      rw [show 131 = 2+129 by rfl, shift, pair, fold 47 (4*s%95) 128]
      exact eq.symm
    have ne := (isolated 93 s 129 131 (by decide) rfl (by decide) meet).1
    exact (by decide : 93 ≠ 95) ne
  · intro y hy eq
    have h := (isolated 95 y 129 129 (by decide) rfl (by decide) eq.symm).2
    exact (show y % 48 ≠ 7 from Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hy)) h
end BinaryIsolation
#print axioms BinaryIsolation.isolated
#print axioms BinaryIsolation.survives
#print axioms BinaryIsolation.death
#print axioms BinaryIsolation.residual

namespace BinaryIsolation
open OMA.S_oeis_a177356

theorem link94 (k : Nat) : rumorSeq 2 94 51 (k+1) = rumorSeq 2 95 7 k := by
  rw [Nat.add_comm k,shift]
  rfl

theorem start94 : rumorSeq 2 94 51 226 = 0 ∧
    ∀ k, k < 226 → rumorSeq 2 94 51 k ≠ 0 ∧
      ∀ n y j, n < 94 → n+j = 94+k → rumorSeq 2 n y j ≠ rumorSeq 2 94 51 k := by
  constructor
  · rw [show 226 = 225+1 by rfl,link94]; exact death
  intro k hk
  cases k with
  | zero =>
    refine ⟨by decide,?_⟩
    intro n y j hn align meet
    have h : rumorSeq 2 n y (j+1) = rumorSeq 2 95 7 0 := by
      rw [shift,align,meet]; rfl
    have bad := (isolated n y 0 (j+1) (.inl (by omega)) (by omega) (by omega) h).1
    omega
  | succ k =>
    rw [link94]
    refine ⟨survives k (by omega),?_⟩
    intro n y j hn align meet
    have bad := (isolated n y k j (.inl (by omega)) (by omega) (by omega) meet).1
    omega

theorem absorbed (n x k : Nat) (zero : rumorSeq 2 n x k = 0) (d : Nat) :
    rumorSeq 2 n x (k+d) = 0 := by
  induction d with
  | zero => exact zero
  | succ d ih => rw [← Nat.add_assoc, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]

-- A fixed solved path can start at a different absolute index.
theorem eventual (n x m y : Nat) (solved : ∃ j, rumorSeq 2 m y j = 0) :
    (∃ k j, n+k = m+j ∧ rumorSeq 2 n x k = rumorSeq 2 m y j) ↔
    ∃ k, rumorSeq 2 n x k = 0 := by
  obtain ⟨b,hb⟩ := solved
  constructor
  · rintro ⟨k,j,aligned,e⟩
    refine ⟨k+b,?_⟩
    rw [shift,aligned,e,← shift,Nat.add_comm j b,absorbed m y b hb]
  · rintro ⟨k,hk⟩
    exact ⟨k+(m+b), b+(n+k), by omega, by rw [absorbed n x k hk,absorbed m y b hb]⟩

-- If two paths are aligned and have their first zero at the next
-- common index after a positive step, their last nonzero states coincide.
theorem lastPositive (n x k : Nat) (hk : 0 < k)
    (live : rumorSeq 2 n x k ≠ 0) (dead : rumorSeq 2 n x (k+1) = 0) :
    2 * rumorSeq 2 n x k = k+1+n := by
  have small : rumorSeq 2 n x k < k+n := by
    cases k with
    | zero => omega
    | succ k => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  rw [rumorSeq] at dead
  by_cases h : 2 * rumorSeq 2 n x k < k+1+n
  · rw [Nat.mod_eq_of_lt h] at dead; omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at dead
  omega

theorem meetBeforeZero (n x m y k j : Nat) (hk : 0 < k) (hj : 0 < j)
    (align : n+k = m+j) (hx : rumorSeq 2 n x k ≠ 0) (hy : rumorSeq 2 m y j ≠ 0)
    (dx : rumorSeq 2 n x (k+1) = 0) (dy : rumorSeq 2 m y (j+1) = 0) :
    rumorSeq 2 n x k = rumorSeq 2 m y j := by
  have a := lastPositive n x k hk hx dx
  have b := lastPositive m y j hj hy dy
  omega
end BinaryIsolation
#print axioms BinaryIsolation.start94
#print axioms BinaryIsolation.eventual
#print axioms BinaryIsolation.meetBeforeZero

namespace BinaryIsolation
open OMA.S_oeis_a177356

-- Attaining a nonzero half at index 2a-1 forces the first zero at 2a.
def Last (n x a : Nat) : Prop :=
  ∃ k, n+k+1 = 2*a ∧ rumorSeq 2 n x k = a

theorem uniqueLast (n x a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (u : Last n x a) (v : Last n x b) : a = b := by
  obtain ⟨k,hk,eka⟩ := u
  obtain ⟨j,hj,ejb⟩ := v
  have dies (s z : Nat) (hs : n+s+1 = 2*z) (e : rumorSeq 2 n x s = z) :
      rumorSeq 2 n x (s+1) = 0 := by
    rw [rumorSeq, e, show s+1+n = 2*z by omega, Nat.mod_self]
  by_cases lt : k < j
  · have p := absorbed n x _ (dies k a hk eka) (j-(k+1))
    rw [show k+1+(j-(k+1))=j by omega,ejb] at p
    omega
  by_cases gt : j < k
  · have p := absorbed n x _ (dies j b hj ejb) (k-(j+1))
    rw [show j+1+(k-(j+1))=k by omega,eka] at p
    omega
  omega

-- Only finitely many first-zero dates can be represented at one finite layer.
-- No assertion that every seed has a first-zero date is used.
theorem finiteDates (n R : Nat) :
    ∃ B, ∀ x, x < R → ∀ a, 0 < a → Last n x a → a ≤ B := by
  induction R with
  | zero => exact ⟨0,fun x hx => by omega⟩
  | succ r ih =>
    obtain ⟨B,h⟩ := ih
    by_cases existsDate : ∃ a, 0 < a ∧ Last n r a
    · obtain ⟨a,pos,date⟩ := existsDate
      refine ⟨B+a,?_⟩
      intro x hx b pb d
      by_cases e : x = r
      · subst x
        have := uniqueLast n r a b pos pb date d
        omega
      have := h x (by omega) b pb d
      omega
    · refine ⟨B,?_⟩
      intro x hx b pb d
      by_cases e : x = r
      · subst x; exact False.elim (existsDate ⟨b,pb,d⟩)
      exact h x (by omega) b pb d

theorem firstStart (a : Nat) (pos : 0 < a) :
    ∃ n x, Last n x a ∧ ∀ m, m < n → ∀ y, ¬ Last m y a := by
  have least (N : Nat) (hit : ∃ x, Last N x a) :
      ∃ n x, Last n x a ∧ ∀ m, m < n → ∀ y, ¬ Last m y a := by
    induction N using Nat.strongRecOn with
    | ind N ih =>
      by_cases prev : ∃ m, m < N ∧ ∃ y, Last m y a
      · obtain ⟨m,hm,e⟩ := prev
        exact ih m hm e
      obtain ⟨x,h⟩ := hit
      exact ⟨N,x,h,fun m hm y e => prev ⟨m,hm,y,e⟩⟩
  exact least (2*a-1) ⟨a,0,by omega,rfl⟩

theorem freshDates (T : Nat) :
    ∃ B, ∀ a, B < a → ∃ n x k, T < n ∧ n+k+1 = 2*a ∧ rumorSeq 2 n x k = a ∧
      rumorSeq 2 n x (k+1) = 0 ∧
      ∀ i, i ≤ k → rumorSeq 2 n x i ≠ 0 ∧
        ∀ m, m < n → ∀ y j, m+j = n+i → rumorSeq 2 m y j ≠ rumorSeq 2 n x i := by
  obtain ⟨B,bound⟩ := finiteDates (T+1) (T+1)
  refine ⟨B+T+2,?_⟩
  intro a ha
  obtain ⟨n,x,⟨k,hk,endval⟩,minimal⟩ := firstStart a (by omega)
  have later : T < n := by
    apply Nat.lt_of_not_ge
    intro early
    let d := T+1-n
    have hd : n+d = T+1 := by unfold d; omega
    have small : rumorSeq 2 n x d < T+1 := by
      have pd : d > 0 := by omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pd)
      rw [hu,rumorSeq,show u+1+n=T+1 by omega]
      exact Nat.mod_lt _ (by omega)
    have e := bound _ small a (by omega) ⟨k-d,by omega,by
      rw [← hd, ← shift, show d+(k-d)=k by omega]; exact endval⟩
    omega
  refine ⟨n,x,k,later,hk,endval,?_,?_⟩
  · rw [rumorSeq,endval,show k+1+n=2*a by omega,Nat.mod_self]
  intro i hi
  constructor
  · intro zero
    have z := absorbed n x i zero (k-i)
    rw [show i+(k-i)=k by omega,endval] at z
    omega
  · intro m hm y j eq meet
    apply minimal m hm y
    refine ⟨j+(k-i),by omega,?_⟩
    rw [shift,meet,eq,← shift,show i+(k-i)=k by omega,endval]
end BinaryIsolation
#print axioms BinaryIsolation.freshDates

namespace BinaryIsolation
open OMA.S_oeis_a177356

theorem longIsolated (T D : Nat) :
    ∃ n x k, T < n ∧ D ≤ k ∧ rumorSeq 2 n x (k+1) = 0 ∧
      ∀ i, i ≤ k → rumorSeq 2 n x i ≠ 0 ∧
        ∀ m, m < n → ∀ y j, m+j = n+i → rumorSeq 2 m y j ≠ rumorSeq 2 n x i := by
  obtain ⟨B,h⟩ := freshDates T
  let y := B+D+2
  let a := 2^D*y
  let m := 2*a-1-D
  have lb : y ≤ a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  have big : B+D+2 ≤ a := lb
  have time : m+D+1 = 2*a := by unfold m; omega
  have straight (i : Nat) (hi : i ≤ D) : rumorSeq 2 m y i = 2^i*y := by
    induction i with
    | zero => simp [rumorSeq]
    | succ i ih =>
      have small : 2^(i+1)*y ≤ a := Nat.mul_le_mul_right y
        (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [rumorSeq, ih (by omega), ← Nat.mul_assoc, ← Nat.pow_succ', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by omega))]
  obtain ⟨n,x,k,late,date,eq,dead,avoid⟩ := h a (by omega)
  have length : D ≤ k := by
    apply Nat.le_of_not_gt
    intro bad
    exact (avoid k (by omega)).2 m (by omega) y D (by omega) ((straight D (by omega)).trans eq.symm)
  exact ⟨n,x,k,late,length,dead,avoid⟩
end BinaryIsolation
#print axioms BinaryIsolation.longIsolated
