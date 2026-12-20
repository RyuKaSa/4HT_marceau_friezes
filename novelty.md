# Novelty

**Status:** no earlier proof found. The result may also be derived from Baur–Parsons–Tschabold 2016 (Remark 4.7), but only with this proof's two key lemmas, which no source states.

This is not a claim that the result is new. It means that the searches below found no earlier proof.

## Search by the model (20 December 2026)

Left to Solve, GitHub, arXiv, MathOverflow, Math StackExchange, and the 2015 survey by S. Morier-Genoud that cites the paper. No proof found.

## Citation search (Claude, 20 December 2026)

- OpenAlex lists 1 paper that cites arXiv 1205.5213: S. Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and combinatorics* (Bull. LMS 2015, [arXiv 1503.05049](https://arxiv.org/abs/1503.05049)). It cites Marceau only for additive friezes, not for the conjecture.
- K. Baur, *Frieze patterns of integers* ([arXiv 2101.05676](https://arxiv.org/abs/2101.05676)), and *Infinite friezes and triangulations* ([arXiv 2007.09411](https://arxiv.org/abs/2007.09411)) do not mention Marceau.

## Relation to Baur–Parsons–Tschabold (checked by RyuKaSa, 20 December 2026)

Baur, Parsons and Tschabold (*Infinite friezes*, European J. Combin. 2016) describe every infinite frieze of positive integers through triangulations. This does not decide whether a given sequence starts such a frieze, and for row k that question is the conjecture. So BPT alone does not imply it.

BPT Remark 4.7 gives a test for periodic sequences. Two neighbouring 1s mean there is no frieze. All entries 2 or more mean there is an infinite frieze. Otherwise, delete a 1, subtract 1 from its two neighbours, and test again. Rows of finite friezes are periodic, so the test applies to them. Combined with two lemmas from this proof, it gives a second proof:
- (a) two 1s in the row are never at distance 1 or 2;
- (b) if a 1 is next to a 2, the entries on the two outer sides are 5 or more.

Two details make this route complete:
- **One deletion per step.** Remark 4.7 deletes one 1 at a time, in a sequence whose shortest period is at least 3. "Delete every 1" is a series of single deletions. This is valid because lemma (a) puts the 1s at distance 3 or more, so each deletion changes only its own two neighbours.
- **Short periods.** A deletion can reduce the shortest period to 2 or 1, and Remark 4.7 then gives no test. Two cases remain.
  - If all entries are 2 or more, the sequence starts an infinite frieze, for every period: 2, 2, 2, … starts one, and BPT Theorem 2.1 allows entries to increase.
  - The only other case is the period (1, c) with c ≥ 4. For c = 4, a direct computation gives the column 1, 1, 3, 2, 5, 3, 7, …, which is positive. Larger c follows by Theorem 2.1.
  - Claude checked numerically, with exact rationals, that (1, 4) and (1, 5) give positive integers with no row of 1s for 29 rows, and that (1, 3) fails.

The two lemmas come from the diamond rule on five rows, and they are the core of this proof. BPT replaces only the last step (the weights and the comparison argument). Tschabold (2015) has a weaker form of (a): no two adjacent 1s. No source states the distance-2 fact or (b).

**Conclusion:** the result follows from BPT 2016 (Remark 4.7) only with an argument that nobody has written down. The status stays "no prior proof found". An expert should confirm this.

## Further checks

- [x] Relation to Baur–Parsons–Tschabold (2016) and Tschabold (2015)
- [ ] Expert confirmation (not yet done)
