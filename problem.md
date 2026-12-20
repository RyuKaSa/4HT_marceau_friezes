# Marceau's conjecture on friezes: the problem

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The problem

A frieze (French: *pavage*) is an array of positive integers. The first line and the last line contain only 1.
Each small diamond with b and c at the sides, a at the top and d at the bottom satisfies b·c - a·d = 1. Example with 5 lines:

```
1   1   1   1   1   1
  1   3   1   3   1   3
    2   2   2   2   2   2
      1   3   1   3   1   3
        1   1   1   1   1   1
```

Take one line of a frieze, but not the first, second, last or second-to-last line. Put it below a line of 1s and continue with the rule.
In the example, the line 2 2 2 ... gives 1, 2, 3, 4, ... without end.

Conjecture (J.-F. Marceau, [Pavages additifs](https://arxiv.org/abs/1205.5213), 2012, in French):
the result is always an infinite array of positive integers, and no last line of 1s occurs.

> _Editor's note (not part of the original text): Marceau states the conjecture for "pavages multiplicatifs" (rows of 1 at the top and bottom, rule bc − ad = 1), and does not say "positive integers" in the hypothesis. The Lean file assumes positive integer entries, as in Conway–Coxeter friezes and in Marceau's example. See [verification.md](verification.md)._
