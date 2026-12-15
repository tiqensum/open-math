theory Two_Pools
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

theorem pool_8_6:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 :: real
  assumes p0: "1 \<le> x0 + x0 + x6"
  assumes p1: "1 \<le> x0 + x1 + x5"
  assumes p2: "1 \<le> x0 + x3 + x3"
  assumes p3: "1 \<le> x1 + x1 + x3"
  assumes p4: "1 \<le> x1 + x1 + x4"
  assumes p5: "1 \<le> x1 + x2 + x3"
  assumes p6: "1 \<le> x2 + x2 + x2"
  assumes total: "34320 * x0 + 288288 * x1 + 393120 * x2 + 218400 * x3 + 50400 * x4 + 4320 * x5 + 96 * x6 + 0 * x7 \<le> h"
  shows "329648 \<le> h"
proof -
  have w0: "96 * 1 \<le> 96 * (x0 + x0 + x6)" using p0 by (intro mult_left_mono) auto
  have w1: "4320 * 1 \<le> 4320 * (x0 + x1 + x5)" using p1 by (intro mult_left_mono) auto
  have w2: "29808 * 1 \<le> 29808 * (x0 + x3 + x3)" using p2 by (intro mult_left_mono) auto
  have w3: "24384 * 1 \<le> 24384 * (x1 + x1 + x3)" using p3 by (intro mult_left_mono) auto
  have w4: "50400 * 1 \<le> 50400 * (x1 + x1 + x4)" using p4 by (intro mult_left_mono) auto
  have w5: "134400 * 1 \<le> 134400 * (x1 + x2 + x3)" using p5 by (intro mult_left_mono) auto
  have w6: "86240 * 1 \<le> 86240 * (x2 + x2 + x2)" using p6 by (intro mult_left_mono) auto
  have eq: "96 * (x0 + x0 + x6) + 4320 * (x0 + x1 + x5) + 29808 * (x0 + x3 + x3) + 24384 * (x1 + x1 + x3) + 50400 * (x1 + x1 + x4) + 134400 * (x1 + x2 + x3) + 86240 * (x2 + x2 + x2) = 34320 * x0 + 288288 * x1 + 393120 * x2 + 218400 * x3 + 50400 * x4 + 4320 * x5 + 96 * x6 + 0 * x7" by (simp add: algebra_simps)
  have lower: "329648 \<le> 34320 * x0 + 288288 * x1 + 393120 * x2 + 218400 * x3 + 50400 * x4 + 4320 * x5 + 96 * x6 + 0 * x7" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

theorem pool_9_7:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 x8 :: real
  assumes p0: "1 \<le> x0 + x0 + x7"
  assumes p1: "1 \<le> x0 + x1 + x6"
  assumes p2: "1 \<le> x0 + x2 + x5"
  assumes p3: "1 \<le> x0 + x3 + x4"
  assumes p4: "1 \<le> x1 + x2 + x4"
  assumes p5: "1 \<le> x1 + x3 + x3"
  assumes p6: "1 \<le> x2 + x2 + x2"
  assumes p7: "1 \<le> x2 + x2 + x3"
  assumes total: "131274 * x0 + 1336608 * x1 + 2339064 * x2 + 1799280 * x3 + 642600 * x4 + 102816 * x5 + 6426 * x6 + 108 * x7 + 0 * x8 \<le> h"
  shows "2119392 \<le> h"
proof -
  have w0: "108 * 1 \<le> 108 * (x0 + x0 + x7)" using p0 by (intro mult_left_mono) auto
  have w1: "6426 * 1 \<le> 6426 * (x0 + x1 + x6)" using p1 by (intro mult_left_mono) auto
  have w2: "102816 * 1 \<le> 102816 * (x0 + x2 + x5)" using p2 by (intro mult_left_mono) auto
  have w3: "21816 * 1 \<le> 21816 * (x0 + x3 + x4)" using p3 by (intro mult_left_mono) auto
  have w4: "620784 * 1 \<le> 620784 * (x1 + x2 + x4)" using p4 by (intro mult_left_mono) auto
  have w5: "709398 * 1 \<le> 709398 * (x1 + x3 + x3)" using p5 by (intro mult_left_mono) auto
  have w6: "299376 * 1 \<le> 299376 * (x2 + x2 + x2)" using p6 by (intro mult_left_mono) auto
  have w7: "358668 * 1 \<le> 358668 * (x2 + x2 + x3)" using p7 by (intro mult_left_mono) auto
  have eq: "108 * (x0 + x0 + x7) + 6426 * (x0 + x1 + x6) + 102816 * (x0 + x2 + x5) + 21816 * (x0 + x3 + x4) + 620784 * (x1 + x2 + x4) + 709398 * (x1 + x3 + x3) + 299376 * (x2 + x2 + x2) + 358668 * (x2 + x2 + x3) = 131274 * x0 + 1336608 * x1 + 2339064 * x2 + 1799280 * x3 + 642600 * x4 + 102816 * x5 + 6426 * x6 + 108 * x7 + 0 * x8" by (simp add: algebra_simps)
  have lower: "2119392 \<le> 131274 * x0 + 1336608 * x1 + 2339064 * x2 + 1799280 * x3 + 642600 * x4 + 102816 * x5 + 6426 * x6 + 108 * x7 + 0 * x8" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] w7] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

theorem pool_8_7:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 :: real
  assumes p0: "1 \<le> x0 + x0 + x7"
  assumes p1: "1 \<le> x0 + x1 + x6"
  assumes p2: "1 \<le> x0 + x3 + x4"
  assumes p3: "1 \<le> x1 + x1 + x5"
  assumes p4: "1 \<le> x1 + x2 + x4"
  assumes p5: "1 \<le> x1 + x3 + x3"
  assumes p6: "1 \<le> x2 + x2 + x2"
  assumes p7: "1 \<le> x2 + x2 + x3"
  assumes total: "19305 * x0 + 210210 * x1 + 378378 * x2 + 286650 * x3 + 95550 * x4 + 13230 * x5 + 630 * x6 + 6 * x7 \<le> h"
  shows "334653 \<le> h"
proof -
  have w0: "6 * 1 \<le> 6 * (x0 + x0 + x7)" using p0 by (intro mult_left_mono) auto
  have w1: "630 * 1 \<le> 630 * (x0 + x1 + x6)" using p1 by (intro mult_left_mono) auto
  have w2: "18663 * 1 \<le> 18663 * (x0 + x3 + x4)" using p2 by (intro mult_left_mono) auto
  have w3: "13230 * 1 \<le> 13230 * (x1 + x1 + x5)" using p3 by (intro mult_left_mono) auto
  have w4: "76887 * 1 \<le> 76887 * (x1 + x2 + x4)" using p4 by (intro mult_left_mono) auto
  have w5: "106233 * 1 \<le> 106233 * (x1 + x3 + x3)" using p5 by (intro mult_left_mono) auto
  have w6: "63483 * 1 \<le> 63483 * (x2 + x2 + x2)" using p6 by (intro mult_left_mono) auto
  have w7: "55521 * 1 \<le> 55521 * (x2 + x2 + x3)" using p7 by (intro mult_left_mono) auto
  have eq: "6 * (x0 + x0 + x7) + 630 * (x0 + x1 + x6) + 18663 * (x0 + x3 + x4) + 13230 * (x1 + x1 + x5) + 76887 * (x1 + x2 + x4) + 106233 * (x1 + x3 + x3) + 63483 * (x2 + x2 + x2) + 55521 * (x2 + x2 + x3) = 19305 * x0 + 210210 * x1 + 378378 * x2 + 286650 * x3 + 95550 * x4 + 13230 * x5 + 630 * x6 + 6 * x7" by (simp add: algebra_simps)
  have lower: "334653 \<le> 19305 * x0 + 210210 * x1 + 378378 * x2 + 286650 * x3 + 95550 * x4 + 13230 * x5 + 630 * x6 + 6 * x7" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] w7] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

theorem pool_8_8:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 :: real
  assumes p0: "1 \<le> x0 + x1 + x7"
  assumes p1: "1 \<le> x0 + x4 + x4"
  assumes p2: "1 \<le> x1 + x1 + x6"
  assumes p3: "1 \<le> x1 + x2 + x5"
  assumes p4: "1 \<le> x1 + x3 + x3"
  assumes p5: "1 \<le> x1 + x3 + x4"
  assumes p6: "1 \<le> x2 + x2 + x4"
  assumes p7: "1 \<le> x2 + x3 + x3"
  assumes total: "10296 * x0 + 144144 * x1 + 336336 * x2 + 336336 * x3 + 152880 * x4 + 30576 * x5 + 2352 * x6 + 48 * x7 \<le> h"
  shows "337656 \<le> h"
proof -
  have w0: "48 * 1 \<le> 48 * (x0 + x1 + x7)" using p0 by (intro mult_left_mono) auto
  have w1: "10248 * 1 \<le> 10248 * (x0 + x4 + x4)" using p1 by (intro mult_left_mono) auto
  have w2: "2352 * 1 \<le> 2352 * (x1 + x1 + x6)" using p2 by (intro mult_left_mono) auto
  have w3: "30576 * 1 \<le> 30576 * (x1 + x2 + x5)" using p3 by (intro mult_left_mono) auto
  have w4: "96576 * 1 \<le> 96576 * (x1 + x3 + x3)" using p4 by (intro mult_left_mono) auto
  have w5: "12240 * 1 \<le> 12240 * (x1 + x3 + x4)" using p5 by (intro mult_left_mono) auto
  have w6: "120144 * 1 \<le> 120144 * (x2 + x2 + x4)" using p6 by (intro mult_left_mono) auto
  have w7: "65472 * 1 \<le> 65472 * (x2 + x3 + x3)" using p7 by (intro mult_left_mono) auto
  have eq: "48 * (x0 + x1 + x7) + 10248 * (x0 + x4 + x4) + 2352 * (x1 + x1 + x6) + 30576 * (x1 + x2 + x5) + 96576 * (x1 + x3 + x3) + 12240 * (x1 + x3 + x4) + 120144 * (x2 + x2 + x4) + 65472 * (x2 + x3 + x3) = 10296 * x0 + 144144 * x1 + 336336 * x2 + 336336 * x3 + 152880 * x4 + 30576 * x5 + 2352 * x6 + 48 * x7" by (simp add: algebra_simps)
  have lower: "337656 \<le> 10296 * x0 + 144144 * x1 + 336336 * x2 + 336336 * x3 + 152880 * x4 + 30576 * x5 + 2352 * x6 + 48 * x7" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] w7] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

theorem pool_9_8:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 x8 :: real
  assumes p0: "1 \<le> x0 + x0 + x8"
  assumes p1: "1 \<le> x0 + x1 + x7"
  assumes p2: "1 \<le> x0 + x4 + x4"
  assumes p3: "1 \<le> x1 + x1 + x5"
  assumes p4: "1 \<le> x1 + x1 + x6"
  assumes p5: "1 \<le> x1 + x2 + x4"
  assumes p6: "1 \<le> x1 + x3 + x4"
  assumes p7: "1 \<le> x2 + x2 + x4"
  assumes p8: "1 \<le> x2 + x3 + x3"
  assumes total: "72930 * x0 + 933504 * x1 + 2079168 * x2 + 2079168 * x3 + 999600 * x4 + 228480 * x5 + 22848 * x6 + 816 * x7 + 6 * x8 \<le> h"
  shows "2138840 \<le> h"
proof -
  have w0: "6 * 1 \<le> 6 * (x0 + x0 + x8)" using p0 by (intro mult_left_mono) auto
  have w1: "816 * 1 \<le> 816 * (x0 + x1 + x7)" using p1 by (intro mult_left_mono) auto
  have w2: "72102 * 1 \<le> 72102 * (x0 + x4 + x4)" using p2 by (intro mult_left_mono) auto
  have w3: "228480 * 1 \<le> 228480 * (x1 + x1 + x5)" using p3 by (intro mult_left_mono) auto
  have w4: "22848 * 1 \<le> 22848 * (x1 + x1 + x6)" using p4 by (intro mult_left_mono) auto
  have w5: "269248 * 1 \<le> 269248 * (x1 + x2 + x4)" using p5 by (intro mult_left_mono) auto
  have w6: "160784 * 1 \<le> 160784 * (x1 + x3 + x4)" using p6 by (intro mult_left_mono) auto
  have w7: "425364 * 1 \<le> 425364 * (x2 + x2 + x4)" using p7 by (intro mult_left_mono) auto
  have w8: "959192 * 1 \<le> 959192 * (x2 + x3 + x3)" using p8 by (intro mult_left_mono) auto
  have eq: "6 * (x0 + x0 + x8) + 816 * (x0 + x1 + x7) + 72102 * (x0 + x4 + x4) + 228480 * (x1 + x1 + x5) + 22848 * (x1 + x1 + x6) + 269248 * (x1 + x2 + x4) + 160784 * (x1 + x3 + x4) + 425364 * (x2 + x2 + x4) + 959192 * (x2 + x3 + x3) = 72930 * x0 + 933504 * x1 + 2079168 * x2 + 2079168 * x3 + 999600 * x4 + 228480 * x5 + 22848 * x6 + 816 * x7 + 6 * x8" by (simp add: algebra_simps)
  have lower: "2138840 \<le> 72930 * x0 + 933504 * x1 + 2079168 * x2 + 2079168 * x3 + 999600 * x4 + 228480 * x5 + 22848 * x6 + 816 * x7 + 6 * x8" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] w7] w8] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

theorem pool_9_9:
  fixes h x0 x1 x2 x3 x4 x5 x6 x7 x8 :: real
  assumes p0: "1 \<le> x0 + x0 + x8"
  assumes p1: "1 \<le> x0 + x1 + x7"
  assumes p2: "1 \<le> x0 + x3 + x5"
  assumes p3: "1 \<le> x1 + x1 + x6"
  assumes p4: "1 \<le> x1 + x2 + x5"
  assumes p5: "1 \<le> x1 + x4 + x4"
  assumes p6: "1 \<le> x2 + x2 + x4"
  assumes p7: "1 \<le> x2 + x2 + x5"
  assumes p8: "1 \<le> x3 + x3 + x3"
  assumes total: "38610 * x0 + 617760 * x1 + 1729728 * x2 + 2201472 * x3 + 1375920 * x4 + 423360 * x5 + 60480 * x6 + 3456 * x7 + 54 * x8 \<le> h"
  shows "2150280 \<le> h"
proof -
  have w0: "54 * 1 \<le> 54 * (x0 + x0 + x8)" using p0 by (intro mult_left_mono) auto
  have w1: "3456 * 1 \<le> 3456 * (x0 + x1 + x7)" using p1 by (intro mult_left_mono) auto
  have w2: "35046 * 1 \<le> 35046 * (x0 + x3 + x5)" using p2 by (intro mult_left_mono) auto
  have w3: "60480 * 1 \<le> 60480 * (x1 + x1 + x6)" using p3 by (intro mult_left_mono) auto
  have w4: "58212 * 1 \<le> 58212 * (x1 + x2 + x5)" using p4 by (intro mult_left_mono) auto
  have w5: "435132 * 1 \<le> 435132 * (x1 + x4 + x4)" using p5 by (intro mult_left_mono) auto
  have w6: "505656 * 1 \<le> 505656 * (x2 + x2 + x4)" using p6 by (intro mult_left_mono) auto
  have w7: "330102 * 1 \<le> 330102 * (x2 + x2 + x5)" using p7 by (intro mult_left_mono) auto
  have w8: "722142 * 1 \<le> 722142 * (x3 + x3 + x3)" using p8 by (intro mult_left_mono) auto
  have eq: "54 * (x0 + x0 + x8) + 3456 * (x0 + x1 + x7) + 35046 * (x0 + x3 + x5) + 60480 * (x1 + x1 + x6) + 58212 * (x1 + x2 + x5) + 435132 * (x1 + x4 + x4) + 505656 * (x2 + x2 + x4) + 330102 * (x2 + x2 + x5) + 722142 * (x3 + x3 + x3) = 38610 * x0 + 617760 * x1 + 1729728 * x2 + 2201472 * x3 + 1375920 * x4 + 423360 * x5 + 60480 * x6 + 3456 * x7 + 54 * x8" by (simp add: algebra_simps)
  have lower: "2150280 \<le> 38610 * x0 + 617760 * x1 + 1729728 * x2 + 2201472 * x3 + 1375920 * x4 + 423360 * x5 + 60480 * x6 + 3456 * x7 + 54 * x8" using add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF add_mono[OF w0 w1] w2] w3] w4] w5] w6] w7] w8] by (simp only: eq mult_1_right; simp)
  show ?thesis using lower total by (rule order_trans)
qed

end
