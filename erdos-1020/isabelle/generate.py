"""Read the exact weights from rows.txt. Isabelle checks the linear implications."""
import ast,math,pathlib
text = r"""theory Two_Pools
  imports Complex_Main
begin

text \<open>Algebraic core of the two-pool argument. The assumptions represent missing fractions for valid block patterns and the count of holes. The combinatorial realization of these assumptions is outside this theory.\<close>

lemma average_block:
  fixes f g h :: "'a => real"
  assumes "finite A" and "\<And>a. a \<in> A \<Longrightarrow> 1 \<le> f a + g a + h a"
  shows "real (card A) \<le> sum f A + sum g A + sum h A"
proof -
  have "sum (\<lambda>_. 1::real) A \<le> sum (\<lambda>a. f a + g a + h a) A"
    using assms by (intro sum_mono) auto
  then show ?thesis by (simp add: sum.distrib)
qed

"""
for l in pathlib.Path('../rows.txt').read_text().splitlines():
    r,d,H,rows=ast.literal_eval(l)
    xs=' '.join('x'+str(i) for i in range(r))
    text+=f'theorem pool_{r}_{d}:\n  fixes h {xs} :: real\n'
    for j,((a,b,c),w) in enumerate(rows):
        assert d-1<=a+b+c<=d
        text+=f'  assumes p{j}: "1 \\<le> x{a} + x{b} + x{c}"\n'
    lhs=' + '.join(f'{(3 if i==0 else 6)*math.comb(d,i)*math.comb(3*r-2-d,r-1-i)} * x{i}' for i in range(r))
    text+=f'  assumes total: "{lhs} \\<le> h"\n  shows "{H} \\<le> h"\nproof -\n'
    for j,((a,b,c),w) in enumerate(rows):
        text+=f'  have w{j}: "{w} * 1 \\<le> {w} * (x{a} + x{b} + x{c})" using p{j} by (intro mult_left_mono) auto\n'
    expr='w0'
    for j in range(1,len(rows)):
        expr='add_mono[OF '+expr+' w'+str(j)+']'
    rhs=' + '.join(f'{w} * (x{a} + x{b} + x{c})' for (a,b,c),w in rows)
    text+=f'  have eq: "{rhs} = {lhs}" by (simp add: algebra_simps)\n'
    text+=f'  have lower: "{H} \\<le> {lhs}" using {expr} by (simp only: eq mult_1_right; simp)\n'
    text+='  show ?thesis using lower total by (rule order_trans)\nqed\n\n'
pathlib.Path('Two_Pools.thy').write_text(text+'end\n')
