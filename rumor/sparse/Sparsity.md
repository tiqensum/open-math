# The admissible fraction tends to zero

At depth L ≥ 1 take a word of bits b₀,…,b_{L−1}, numbered backwards from the candidate return index M. Write

    A = Σ bᵢ 2ⁱ ,    B = Σ i bᵢ 2ⁱ .

Call M admissible if 1 + MA ≡ B modulo 2ᴸ for some word. This is the same arithmetic test used in [the previous sieve](../balance/README.md). Let p(L) denote the fraction of admissible residues modulo 2ᴸ.

**Claim.** For every h ≥ 1, put d₁ = 1 and dᵢ₊₁ = dᵢ + 2^(dᵢ). Set k = dₕ. Then p(L) ≤ 1/2^(h+1) for every L ≥ 2^(k+1) + k. Consequently p(L) tends to zero. The thresholds grow very fast. This is an asymptotic result, not a proposed improvement on the practical enumeration at L = 20.

## Proof

Every solution requires b₀ = 1 by parity. Conversely, each word with b₀ = 1 determines exactly one residue M because A is odd. A longer word reduces to its shorter prefix when the congruence is reduced to the corresponding power of two.

Fix one low residue c modulo 2ᵏ with 0 ≤ c < 2ᵏ. Use the same intermediate depth q = 2ᵏ + c + k for the entire class. We have k ≤ q ≤ L. For each d in the list d₁,…,dₕ, the index i = q−d lies in [k,q) and is distinct. All subsequent differences in the list are divisible by 2ᵈ, so 2ᵈ divides k−d. Hence i ≡ c ≡ M modulo 2ᵈ. Changing bit i in the length-q test changes the difference of its sides by ±(M−i)2ⁱ, a multiple of 2^q. These h bits can be changed independently without affecting validity. Every admissible M in this class at depth q thus has at least 2ʰ witnessing words of length q.

Write Nₖ(c) for the number of length-k words witnessing c. Exactly Nₖ(c)·2^(q−k) words of length q determine an M reducing to c, because each of the Nₖ(c) prefixes extends freely. At most Nₖ(c)·2^(q−k)/2ʰ different residues can occur in this class at depth q. Each has 2^(L−q) possible lifts to depth L. Sum the resulting bounds over c, even though q varies with c. Since Σ Nₖ(c) = 2^(k−1), the total is at most 2^(L−1−h). This proves the claim.

## Scope

The same bound applies to shifted candidate indices m = M+1. A fixed starting trajectory can return only in admissible classes after the first L−1 steps. Thus for every fixed h the upper natural density of its returns is at most 1/2^(h+1). In particular the return set has natural density zero. The result controls the fraction surviving the **universal suffix test**, even when the initial state varies. An infinite set may have density zero, so neither eventual absence of returns nor infinitely many returns follows.
