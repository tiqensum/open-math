theory Pair_Cuts
  imports Complex_Main
begin

type_synonym profile = "nat => nat"

definition blocked :: "(profile => bool) => bool" where
 "blocked F = (ALL a b c d. F a --> F b --> F c --> F d -->
    (EX t. t < a t + b t + c t + d t))"

definition conflict :: "profile => profile => bool" where
 "conflict a b = (EX k::nat. 1 <= k & k <= 3 &
    (ALL t. k * a t + (4-k) * b t <= t))"

definition hit :: "(profile => bool) => profile => real" where
 "hit F a = (if F a then 1 else 0)"

lemma incompatible:
 assumes bl: "blocked F" and co: "conflict a b" and fa: "F a" and fb: "F b"
 shows False
proof -
 obtain k::nat where k: "1 <= k" "k <= 3" and cap: "ALL t. k * a t + (4-k) * b t <= t"
   using co unfolding conflict_def by blast
 have "k=1 | k=2 | k=3" using k by arith
 then show False
 proof (elim disjE)
  assume "k=1"
  obtain t where "t < a t + b t + b t + b t" using bl fa fb unfolding blocked_def by blast
  then show False using cap[rule_format,of t] \<open>k=1\<close> by (simp; arith)
 next
  assume "k=2"
  obtain t where "t < a t + a t + b t + b t" using bl fa fb unfolding blocked_def by blast
  then show False using cap[rule_format,of t] \<open>k=2\<close> by (simp; arith)
 next
  assume "k=3"
  obtain t where "t < a t + a t + a t + b t" using bl fa fb unfolding blocked_def by blast
  then show False using cap[rule_format,of t] \<open>k=3\<close> by (simp; arith)
 qed
qed

theorem pair_cut:
 assumes "blocked F" "conflict a b"
 shows "hit F a + hit F b <= 1"
 using incompatible[OF assms] unfolding hit_def by (auto split: if_splits)

theorem clique_cut:
 fixes P :: "'a => profile"
 assumes bl: "blocked F" and fin: "finite I"
 and clique: "!!i j. i \<in> I ==> j \<in> I ==> i ~= j ==> conflict (P i) (P j)"
 shows "(\<Sum>i\<in>I. hit F (P i)) <= 1"
proof (cases "EX i. i \<in> I & F (P i)")
 case True
 then obtain j where j: "j \<in> I" "F (P j)" by blast
 have z: "!!i. i \<in> I ==> i ~= j ==> hit F (P i) = 0"
  using incompatible[OF bl] clique j unfolding hit_def by metis
 have "(\<Sum>i\<in>I. hit F (P i)) = hit F (P j)"
  by (subst sum.remove[OF fin j(1)]) (simp add: z)
 then show ?thesis using j by (simp add: hit_def)
next
 case False
 then show ?thesis by (auto simp: hit_def)
qed

definition spike :: "nat => nat => profile" where
 "spike r j t = max (min j (t+1-3*j)) (min r (t-(3*r+1)))"

lemma spike_bound:
 assumes "1 <= j" "j <= r"
 shows "4 * spike r j t <= t+1" "4 * spike r j t = t+1 \<longleftrightarrow> t+1=4*j"
 unfolding spike_def
 apply (insert assms)
 apply (auto simp: min_def max_def; presburger)
 apply (auto simp: min_def max_def; presburger)
 done

lemma common_colour:
 assumes "j >= 1" "j <= a (4*j-1)" "j <= b (4*j-1)"
 shows "~conflict a b"
proof
 assume "conflict a b"
 then obtain k::nat where k: "1 <= k" "k <= 3" and cap: "ALL t. k * a t + (4-k) * b t <= t"
   unfolding conflict_def by blast
 have "k=1 | k=2 | k=3" using k by arith
 then show False using cap[rule_format,of "4*j-1"] assms by (elim disjE; simp; arith)
qed

lemma spike_clique:
 assumes i: "i \<in> {1..r}" and j: "j \<in> {1..r}" and ne: "i ~= j"
 shows "conflict (spike r i) (spike r j)"
proof -
 have b: "!!t. 2 * spike r i t + 2 * spike r j t <= t"
 proof -
  fix t
  have bi: "4 * spike r i t <= t+1" "4 * spike r i t = t+1 \<longleftrightarrow> t+1=4*i"
    using spike_bound[of i r t] i by auto
  have bj: "4 * spike r j t <= t+1" "4 * spike r j t = t+1 \<longleftrightarrow> t+1=4*j"
    using spike_bound[of j r t] j by auto
  show "2 * spike r i t + 2 * spike r j t <= t" using bi bj ne by arith
 qed
 show ?thesis unfolding conflict_def by (rule exI[of _ 2]) (simp add:b)
qed

definition half :: "profile => real" where
 "half a = (if EX t. 4 * a t > t then 1/2 else 0)"

lemma all_pairs: "half a + half b <= 1"
 unfolding half_def by (auto split: if_splits)

lemma monotone_half:
 assumes "!!t. a t <= b t"
 shows "half a <= half b"
proof -
 have "!!t. t < 4 * a t ==> t < 4 * b t" using assms by (meson mult_le_mono2 order_less_le_trans)
 then show ?thesis unfolding half_def by (auto split: if_splits; blast)
qed

lemma spike_alive:
 assumes "j \<in> {1..r}"
 shows "half (spike r j) = 1/2"
proof -
 have "4 * spike r j (4*j-1) = (4*j-1)+1"
   using spike_bound(2)[of j r "4*j-1"] assms by auto
 then have "EX t. 4 * spike r j t > t" by (rule_tac x="4*j-1" in exI) simp
 then show ?thesis by (simp add: half_def)
qed

theorem fractional_gap:
 assumes "3 <= r"
 shows "1 < (\<Sum>j\<in>{1..r}. half (spike r j))"
proof -
 have "(\<Sum>j\<in>{1..r}. half (spike r j)) = (\<Sum>j\<in>{1..r}. (1/2::real))"
  by (rule sum.cong) (rule refl, rule spike_alive, assumption)
 then show ?thesis using assms by (simp; linarith)
qed
end
