# Verification

Three separate levels. A higher level does not replace a lower level.

## Level 1: Lean kernel

- **Status:** passed, 2026-12-20.
- **Command:** `lean proof/Proof.lean` with Lean 4.29.0 (arm64 macOS), core library only.
- **Output:** `marceau` and `marceau_infinite` depend only on `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean.
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.

## Level 2: statement fidelity (Claude, AI review)

- **Status:** passed with one interpretation, 2026-12-20.
- **Compared with:** J.-F. Marceau, *Pavages additifs*, arXiv 1205.5213v1 (the only version): Section 2 (definition of "pavage multiplicatif" and the numbering of rows) and Section 5 (the conjecture).
- **Matches:**
  - Rows are numbered from 1, and row 1 and row n contain only 1, as in Lean `Pavage` (paper p. 2: "la ligne 1 et la ligne n sont composées uniquement de 1").
  - The diamond rule bc − ad = 1 (paper p. 1). Lean fixes the positions of a, b, c, d in its index scheme. I checked this convention numerically: with the Lean rule, Marceau's 6-row example (second row 1 2 2 2 2 1 5) gives exactly the rows printed on p. 1. Its third row, put below a row of 1s, gives exactly the rows printed on p. 10 (15 3 2 8 8 2 3, then 11 5 5 21 5 5, 8 18 12 13 13 12 18, 13 43 31 8 31 43).
  - Allowed rows: "une ligne autre que la première, deuxième, la dernière ou l'avant-dernière ligne d'un pavage à cinq lignes ou plus" is Lean's 3 ≤ k ≤ n − 2.
  - Conclusion: "un pavage infini (n'ayant pas de ligne de 1 à la fin) composé uniquement d'entiers positifs" is Lean's `InfinitePavage`: positive integers, the same rule, and no later row of only 1s. Lean also proves that this continuation is unique.
- **Interpretation (not a gap in the proof):** Marceau's definition of a "pavage multiplicatif" does not say "positive integers". The Lean file assumes positive integer entries. This is the only reading under which the conclusion "entiers positifs" makes sense, it matches the Conway–Coxeter friezes the paper works with (property P. 3), and it matches Marceau's example.
- **More general than the paper:** Lean does not assume that the frieze is periodic. Conway–Coxeter friezes are always periodic, so nothing is lost.
- **Limits of this review:** it was done by an AI model of the same family that wrote the proof. It does not replace level 3.

## Level 3: human review (RyuKaSa)

- **Status:** passed, 2026-12-20.
- **Read:** the definitions, `Statement` and the tests (`proof/Proof.lean` lines 1-62), and the final theorems (lines 345-372).
- **Finding:** both `marceau` and `marceau_infinite` are proved, and the statement is faithful to Marceau's conjecture.
- **Reviewer:** RyuKaSa. Background in machine learning, not in frieze patterns.
- **Expert review:** not yet.
