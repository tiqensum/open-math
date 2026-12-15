# The number of admissible residues still grows exponentially

Let C(L) count the admissible residues modulo 2ᴸ for the suffix test 1 + MA ≡ B. Then for even L ≥ 4,

    C(L+8) ≥ 72 C(L).

Thus C(4+8t) ≥ 2·72ᵗ. This is compatible with the vanishing relative density. It rules out any attempt to reduce the universal suffix filter to a fixed number of residue classes by increasing depth. It does not count returns on a single orbit.

**Proof.** Any admissible M is odd. Write j = L−1, which is odd. In a witnessing word at depth L the last bit, at position j, contributes (M−j)2ʲ, divisible by 2ᴸ. Set that bit to zero. Denote the resulting odd coefficient and offset by A and B and write T = (1+MA−B)/2ᴸ, an integer.

To lift to L+2 choose the bits a,b at positions j,j+1 freely and set bit j+2 to zero. A lift is M′ = M + 2ᴸ u with u in {0,1,2,3}. Divide the new congruence by 2ᴸ. Since j ≥ 3, the products of u with the new bits disappear modulo 4, leaving

    T + A u + a (M−j)/2 + b (M−j−1) ≡ 0 mod 4.

A is odd, so every choice of a,b determines a unique u. Distinct values of the last two terms give distinct lifts. The second coefficient is odd. If the first coefficient modulo 4 is 0, 1, 2 or 3, the possible subset sums have cardinalities 2, 3, 4 or 3 respectively. Indeed two odd coefficients either coincide or are opposite modulo 4, and either case yields three sums.

All descendants preserve M modulo 8. In each two-bit step j increases by two, so the first coefficient decreases by one modulo 4. Every four steps therefore multiply the number of descendants by at least 2·3·4·3 = 72. Distinct parents have disjoint sets of descendants. The initial value C(4) = 2 follows by enumerating the odd words (residues 11 and 15).
