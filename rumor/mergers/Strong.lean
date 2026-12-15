namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356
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

-- If a list contains the first n multiples of a positive a, its length is at least n.
theorem multipleCount (a : Nat) (ha : 0 < a) (n : Nat) (L : List Nat)
    (covers : ∀ r, r < n → a*r ∈ L) : n ≤ L.length := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    have last := covers n (by omega)
    have nonempty : 0 < L.length := by
      cases L with
      | nil => simp at last
      | cons x xs => simp
    have short : n ≤ (L.erase (a*n)).length := by
      apply ih
      intro r hr
      rw [List.mem_erase_of_ne (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hr ha))]
      exact covers r (by omega)
    rw [List.length_erase_of_mem last] at short
    omega

theorem noWrap (t r d : Nat) (h : 4^d*r ≤ t) : walk t r d = 4^d*r := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    have e : 4^(d+1)*r = 4*(4^d*r) := by
      rw [Nat.pow_succ, Nat.mul_comm (4^d) 4, Nat.mul_assoc]
    rw [e] at h
    rw [walk, ih (by omega), e]
    unfold F
    rw [Nat.mod_eq_of_lt (show 4^d*r < t+d+1 by omega),
        Nat.mod_eq_of_lt (show 4*(4^d*r) < 2*(t+d)+3 by omega),
        Nat.mod_eq_of_lt (show 4*(4^d*r) < t+d+2 by omega)]

theorem inheritList (T U d : Nat)
    (none : ∀ t, T ≤ t → t < U → ∀ y, ¬ Gap t d y)
    (t : Nat) (lo : T ≤ t) (hi : t ≤ U) :
    ∃ L : List Nat, L.length = T+1 ∧ ∀ r, r ≤ t → walk t r d ∈ L := by
  induction t with
  | zero =>
    refine ⟨(List.range (T+1)).map (fun r => walk 0 r d), by simp, ?_⟩
    intro r hr
    exact List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩
  | succ t ih =>
    by_cases eq : t+1 = T
    · refine ⟨(List.range (T+1)).map (fun r => walk (t+1) r d), by simp, ?_⟩
      intro r hr
      exact List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨L,len,cover⟩ := ih (by omega) (by omega)
    refine ⟨L.map (F (t+d)),by simp [len],?_⟩
    intro r hr
    have prev : ∃ s, s ≤ t ∧ walk (t+1) (F t s) d = walk (t+1) r d := by
      apply Classical.byContradiction
      intro miss
      exact none t (by omega) (by omega) _ ⟨⟨r,hr,rfl⟩,fun s hs e => miss ⟨s,hs,e⟩⟩
    obtain ⟨s,hs,e⟩ := prev
    have shift (k : Nat) : walk t s (k+1) = walk (t+1) (F t s) k := by
      induction k with
      | zero => simp [walk]
      | succ k h =>
        rw [walk,h,walk,show t+(k+1)=t+1+k by omega]
    exact List.mem_map.mpr ⟨walk t s d,cover s hs,(shift d).trans e⟩

-- For every finite depth and every starting layer there is a later image gap.
theorem fixedDepthFails (T d : Nat) :
    ∃ t y, T ≤ t ∧ t < 4^d*(T+1) ∧ Gap t d y := by
  apply Classical.byContradiction
  intro bad
  have pos : 0 < 4^d := Nat.pow_pos (by decide)
  have hu := Nat.le_mul_of_pos_left (T+1) pos
  obtain ⟨L,len,cover⟩ := inheritList T (4^d*(T+1)) d
    (fun t h k y g => bad ⟨t,y,h,k,g⟩) _ (by omega : T ≤ 4^d*(T+1)) (Nat.le_refl _)
  have contradiction : T+2 ≤ L.length := by
    apply multipleCount (4^d) pos
    intro r hr
    have small := Nat.mul_le_mul_left (4^d) (show r ≤ T+1 by omega)
    rw [← noWrap _ _ _ small]
    exact cover r (by omega)
  omega

-- Track the exact deficit after reaching the upper endpoint without a wrap.
theorem nearPhase (k r j m : Nat) (eq : 4^j*r = 4^k) (h : 4^m*(j+2) < 4^k) :
    walk (4^k) r (j+m) + 4^m*(j+2) = 4^k + (j+m) + 2 := by
  induction m with
  | zero =>
    rw [Nat.add_zero, noWrap _ _ _ (Nat.le_of_eq eq), eq, Nat.pow_zero, Nat.one_mul]
    omega
  | succ m ih =>
    have e : 4^(m+1)*(j+2) = 4*(4^m*(j+2)) := by
      rw [Nat.pow_succ, Nat.mul_comm (4^m) 4, Nat.mul_assoc]
    rw [e] at h
    have prev := ih (by omega)
    have lb := Nat.le_mul_of_pos_left (j+2) (Nat.pow_pos (by decide : 0 < 4) (n:=m))
    let x := walk (4^k) r (j+m)
    let t := 4^k + (j+m)
    change x + 4^m*(j+2) = t+2 at prev
    have ht : 4^k ≤ t := by unfold t; omega
    have high : 4*x = (4*x-(3*t+5))+(t+2)+(2*t+3) := by omega
    have step : F t x = 4*x-(3*t+5) := by
      unfold F
      rw [Nat.mod_eq_of_lt (show x < t+1 by omega)]
      rw [congrArg (fun y => y % (2*t+3) % (t+2)) high]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show 4*x-(3*t+5)+(t+2) < 2*t+3 by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← Nat.add_assoc j m 1, walk,e]
    change F t x + 4*(4^m*(j+2)) = t+1+2
    rw [step]
    omega

-- Distinct phases near the endpoint provide arbitrarily many surviving outputs.
def cost (k m i : Nat) := 4^(m+i)*(k-i+2)

theorem costStrict (k m i j : Nat) (lt : i < j) (le : j ≤ k) :
    cost k m i < cost k m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s : cost k m j < cost k m (j+1) := by
      unfold cost
      rw [← Nat.add_assoc m j 1, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    by_cases eq : i = j
    · rwa [eq]
    exact Nat.lt_trans (ih (by omega) (by omega)) s

theorem phase (k m i : Nat) (le : i ≤ k) (h : cost k m i < 4^k) :
    walk (4^k) (4^i) (k+m) + cost k m i = 4^k + (k+m) + 2 := by
  have e : 4^(k-i)*4^i = 4^k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel le]
  have route := nearPhase k (4^i) (k-i) (m+i) e h
  rw [show k-i+(m+i)=k+m by omega] at route
  exact route

theorem phaseCount (k m n : Nat) (le : n ≤ k+1) (h : ∀ i, i<n → cost k m i < 4^k)
    (L : List Nat) (cover : ∀ i, i<n → walk (4^k) (4^i) (k+m) ∈ L) :
    n ≤ L.length := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    have last := cover n (by omega)
    have nonempty : 0 < L.length := by
      cases L with
      | nil => simp at last
      | cons x xs => simp
    have short : n ≤ (L.erase (walk (4^k) (4^n) (k+m))).length := by
      apply ih (by omega) (fun i a => h i (by omega))
      intro i hi
      have ne : walk (4^k) (4^i) (k+m) ≠ walk (4^k) (4^n) (k+m) := by
        have a := costStrict k m i n hi (by omega)
        have b := phase k m i (by omega) (h i (by omega))
        have c := phase k m n (by omega) (h n (by omega))
        omega
      exact (List.mem_erase_of_ne ne).mpr (cover i (by omega))
    rw [List.length_erase_of_mem last] at short
    omega

theorem unboundedDelay (T k m : Nat) (le : T+1 ≤ k)
    (h : 4^(m+(T+1))*(k-(T+1)+2) < 4^k) :
    ∃ t y, T ≤ t ∧ t < 4^k ∧ Gap t (k+m) y := by
  apply Classical.byContradiction
  intro bad
  have hu : T ≤ 4^k := by
    have aux : ∀ j : Nat, j ≤ 4^j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        have e := Nat.pow_pos (n:=j) (by decide : 0 < 4)
        rw [Nat.pow_succ]
        omega
    exact Nat.le_trans (by omega) (aux k)
  obtain ⟨L,len,cover⟩ := inheritList T (4^k) (k+m)
    (fun t ht lt y g => bad ⟨t,y,ht,lt,g⟩) _ hu (Nat.le_refl _)
  have all : ∀ i, i < T+2 → cost k m i < 4^k := by
    intro i hi
    by_cases eq : i = T+1
    · rw [eq]; exact h
    exact Nat.lt_trans (costStrict k m i (T+1) (by omega) le) h
  have large : T+2 ≤ L.length := by
    apply phaseCount k m _ (by omega) all
    intro i hi
    apply cover
    have p := Nat.le_mul_of_pos_right (4^i) (Nat.pow_pos (n:=k-i) (by decide : 0 < 4))
    rw [← Nat.pow_add, show i+(k-i)=k by omega] at p
    exact p
  omega

-- Select the least seed producing a gap. It cannot have merged at any earlier depth.
theorem persists (u a b i j : Nat) (le : i ≤ j) (e : walk u a i = walk u b i) :
    walk u a j = walk u b j := by
  induction j with
  | zero => rw [show i=0 by omega] at e; exact e
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq] at e; exact e
    rw [walk, walk, ih (by omega)]

theorem leastWitness (t d y : Nat) (g : Gap t d y) :
    ∃ r, 0 < r ∧ r ≤ t+1 ∧ walk (t+1) r d = y ∧
      (∀ i, i ≤ d → ∀ s, s ≤ t → walk (t+1) (F t s) i ≠ walk (t+1) r i) ∧
      (∀ i, i ≤ d → ∀ a, a < r → walk (t+1) a i ≠ walk (t+1) r i) := by
  have least (n : Nat) (hit : walk (t+1) n d = y) :
      ∃ r, r ≤ n ∧ walk (t+1) r d = y ∧ ∀ a, a < r → walk (t+1) a d ≠ y := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases prev : ∃ a, a < n ∧ walk (t+1) a d = y
      · obtain ⟨a,ha,e⟩ := prev
        obtain ⟨r,hr,p,q⟩ := ih a ha e
        exact ⟨r,by omega,p,q⟩
      · exact ⟨n,Nat.le_refl _,hit,fun a h e => prev ⟨a,h,e⟩⟩
  obtain ⟨⟨n,hn,e⟩,none⟩ := g
  obtain ⟨r,hr,er,small⟩ := least n e
  have nz : r ≠ 0 := by
    intro z
    exact none 0 (by omega) (by simpa [F,z] using er)
  exact ⟨r,by omega,by omega,er,
    fun i hi s hs p => none s hs ((persists _ _ _ _ _ hi p).trans er),
    fun i hi a ha p => small a ha ((persists _ _ _ _ _ hi p).trans er)⟩
end OddLayers
#print axioms OddLayers.fixedDepthFails
#print axioms OddLayers.unboundedDelay
#print axioms OddLayers.leastWitness
