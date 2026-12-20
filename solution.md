# Marceau's conjecture on friezes: the solution

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The idea of the proof

Let x(i) be the numbers of the line. The rule for this line and its four nearest lines gives:
- Two numbers 1 are never at distance 1 or 2.
- If x(i) = 1 and one neighbour is 2, then the other neighbour is 5 or more. The number after the 2 is also 5 or more.

Now give each place a weight V(i):
- 3, if x(i) = 1 and a neighbour is 2
- 2, if x(i) = 1 and no neighbour is 2
- 2, if x(i) = 2 and a neighbour is 1
- 1, in all other cases

A short check shows V(i-1) + V(i+1) ≤ x(i)·V(i). With such weights, all the new lines are positive (a standard comparison argument).

The proof uses only five consecutive lines of positive integers. Thus the same result is true for each line k ≥ 3 of an infinite frieze.

## How to read the Lean file

You must read only the input and the output.

| Lines | Content |
|---|---|
| 13-39 | **Input:** `Pavage`, `InfinitePavage`, `Statement` |
| 40-58 | A test: the example above |
| 346-368 | **Output:** `marceau` (the conjecture) and `marceau_infinite` (infinite friezes) |

To check it, paste `Proof.lean` into live.lean-lang.org, or run `lean Proof.lean` with Lean 4.29 (a few seconds).
