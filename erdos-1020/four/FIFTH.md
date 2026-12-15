# Adding a fifth exterior

The four-exterior argument gave h≥449,397 in rank eight and h≥3,164,777 in rank nine for any strict improvement. In either case e>h exceeds four times B(r,4), so after selecting the four teams used in the last step there is a fifth team at distance at least four from each predecessor. In its pool mark four players from each predecessor. A block hitting all four marks is outside every earlier pool, so all holes charged to it are new.

The same weighted counting argument works with four marks. Run `python3 fifth.py` to check the bound without external packages. The script distributes the four players of each mark among their overlap cells, finishing with the four singleton cells forced by the remainders. There are 4,079 patterns, reduced to 332 by permuting marks. A profile consists of the counts in each nonempty marked cell and enough unmarked players to fill the block. Keep profiles meeting all four marks. The script generates triples of profiles fitting simultaneously, verifying their total cell requirements including unmarked players. Each such triple gives an inequality whose sum of missing fractions is at least one, by the uniform permutations argument in the four-exterior proof.

Greedily weight each inequality by the largest integer allowed by unused profile capacities, accounting for repetitions. Three orders are tried independently. Only the best total is used per pattern. Optimality is unnecessary. The worst pattern still contributes at least 17,784 or 117,123 new holes, respectively. Thus an improvement requires **at least 467,182 exterior teams in rank eight, or 3,281,901 in rank nine**, for every triple. These are local exclusions only.

AI-assisted draft. Text under CC BY 4.0 and code under Apache-2.0.
