theory Core
imports Complex_Main
begin

lemma variance_to_bound:
  fixes p q a :: real
  assumes hp: "0 < p" and hq: "q < 1/3" and ha: "0 <= a*q*(1-q)"
    and mix: "p^2 * (1-3*q)^2 <= a*p*(1-p)*q*(1-q)"
  shows "p <= a*q*(1-q) / ((1-3*q)^2 + a*q*(1-q))"
proof -
  have pos: "0 < (1-3*q)^2" using hq by (intro zero_less_power) linarith
  have denom: "0 < (1-3*q)^2 + a*q*(1-q)" using pos ha by linarith
  have s: "p*(p*(1-3*q)^2) <= p*(a*(1-p)*q*(1-q))"
    using mix by (simp add: power2_eq_square algebra_simps)
  have "p*(1-3*q)^2 <= a*(1-p)*q*(1-q)" using s hp by simp
  then show ?thesis using denom by (simp only: le_divide_eq; simp add: algebra_simps)
qed

lemma chord:
  fixes q t a :: real
  assumes hq: "0 <= q" and ht: "q <= t" and t: "t <= 1/8"
    and a: "0 <= a" and b: "a <= 1"
  shows "(1-q)*((1-3*t)^2 + a*t*(1-t)) <= (1-t)*((1-3*q)^2 + a*q*(1-q))"
proof -
  have h: "0 <= q*t" using hq ht by (intro mult_nonneg_nonneg) auto
  have h1: "a*(1-q) <= a*1" using a hq by (intro mult_left_mono) auto
  have h2: "a*(1-q)*(1-t) <= a*(1-q)*1" using a hq ht t by (intro mult_left_mono mult_nonneg_nonneg) auto
  have u: "a*(1-q)*(1-t) <= 1" using h1 h2 b by simp
  have f: "0 <= 5-9*(q+t-q*t)-a*(1-q)*(1-t)" using h u ht t by (simp add: algebra_simps; linarith)
  have z: "0 <= (t-q)*(5-9*(q+t-q*t)-a*(1-q)*(1-t))"
    using f ht by (intro mult_nonneg_nonneg) auto
  show ?thesis using z by (simp add: power2_eq_square algebra_simps; linarith)
qed
end
