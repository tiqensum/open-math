theory Middle_Spectral
  imports Complex_Main
begin

text \<open>Conditional spectral estimates. The joint-moment bound and the
disjointness operator estimates enter as hypotheses.\<close>

lemma first_level:
  fixes q b c V X :: real
  assumes pos: "0 < b+c"
    and joint: "0 \<le> q^2 - b*X + c*(V-X)"
  shows "X \<le> (q^2+c*V)/(b+c)"
  using joint pos by (simp add: le_divide_eq algebra_simps)

lemma improved_variance:
  fixes q b c V X L R :: real
  assumes pos: "0 < b+c"
    and joint: "0 \<le> q^2 - b*X + c*(V-X)"
    and order: "R \<le> L"
  shows "L*X + R*(V-X) \<le> R*V + (L-R)*((q^2+c*V)/(b+c))"
proof -
  have "L*X + R*(V-X) = R*V + (L-R)*X" by (simp add: algebra_simps)
  also have "... \<le> R*V + (L-R)*((q^2+c*V)/(b+c))"
    using first_level[OF pos joint] order by (intro add_left_mono mult_left_mono) auto
  finally show ?thesis .
qed

theorem improved_density:
  fixes q b c V X L R p W :: real
  assumes pos: "0 < b+c"
    and joint: "0 \<le> q^2 - b*X + c*(V-X)"
    and order: "R \<le> L" "0 \<le> R"
    and levels: "0 \<le> X" "X \<le> V"
    and prob: "0 \<le> p" "p \<le> 1" "q < 1/3"
    and mix: "p^2 * (1-3*q)^2 \<le> 9*p*(1-p)*(L*X + R*(V-X))"
    and W: "W = R*V + (L-R)*((q^2+c*V)/(b+c))"
  shows "p \<le> 9*W / ((1-3*q)^2 + 9*W)"
proof -
  have upper: "L*X + R*(V-X) \<le> W"
    using improved_variance[OF pos joint order(1)] W by simp
  have "0 \<le> L*X + R*(V-X)"
    using order levels by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
  then have w: "0 \<le> W" using upper by linarith
  have z: "0 < (1-3*q)^2" using prob by (intro zero_less_power) linarith
  have den: "0 < (1-3*q)^2 + 9*W" using w z by linarith
  show ?thesis
  proof (cases "p=0")
    case True
    then show ?thesis using den w by (simp add: le_divide_eq)
  next
    case False
    then have hp: "0 < p" using prob by auto
    have "p^2 * (1-3*q)^2 \<le> 9*p*(1-p)*W"
      using mix upper prob by (intro order_trans[OF mix] mult_left_mono mult_nonneg_nonneg) auto
    then have "p*(p*(1-3*q)^2) \<le> p*(9*(1-p)*W)"
      by (simp add: power2_eq_square algebra_simps)
    then have "p*(1-3*q)^2 \<le> 9*(1-p)*W" using hp by simp
    then show ?thesis using den by (simp add: le_divide_eq algebra_simps)
  qed
qed

lemma density_chord:
  fixes q t a b :: real
  assumes hq: "0 \<le> q" and ht: "q \<le> t" and t: "t \<le> 1/4"
    and a: "0 \<le> a" and b: "0 \<le> b" and bound: "a+b*t \<le> 1"
  shows "(a+b*q)*((1-3*t)^2 + t*(a+b*t)) \<le> (a+b*t)*((1-3*q)^2 + q*(a+b*q))"
proof -
  have mq: "q*t \<le> (1/4)*(1/4)" using hq ht t by (intro mult_mono) auto
  have l: "0 \<le> a*(5-9*(q+t))" using a ht t by (intro mult_nonneg_nonneg) auto
  have r: "0 \<le> b*(1-9*(q*t)-q)" using b ht t mq by (intro mult_nonneg_nonneg) auto
  have g: "(a+b*q)*(a+b*t) \<le> (a+b*q)*1"
    using bound a b hq by (intro mult_left_mono add_nonneg_nonneg mult_nonneg_nonneg) auto
  have v: "0 \<le> a*(6-9*(q+t))+b*(1-9*q*t)-(a+b*q)*(a+b*t)"
    using l r g by (simp add: algebra_simps; linarith)
  have z: "0 \<le> (t-q)*(a*(6-9*(q+t))+b*(1-9*q*t)-(a+b*q)*(a+b*t))"
    using v ht by (intro mult_nonneg_nonneg) auto
  show ?thesis using z by (simp add: power2_eq_square algebra_simps; linarith)
qed
end
