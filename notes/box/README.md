# Minimal-surface integral boxes are not unique

## The question

For a volume n ≥ 1 and a dimension k ≥ 2, choose positive integers d₁ ≤ … ≤ d_k with
d₁⋯d_k = n so that the surface 2·Σᵢ Πⱼ≠ᵢ dⱼ of the box is as small as possible. Because the
volume is fixed, this is the same as minimising Σᵢ 1/dᵢ.

J. Rotgé and G. Tenenbaum, *On integral boxes of minimal surface*, J. Number Theory 289 (2026)
85–95, arXiv:2602.02349, write (§1):

> We note in passing that uniqueness of the solution to problem (P_{n,k}) is not necessarily
> granted in the general case. We leave this question open for the time being and merely indicate
> that numerical tests show that uniqueness holds for k ∈ {3, 4, 5} and n ≤ 10⁸.

For k = 2 the minimiser is unique: it is (max{d | n : d ≤ √n}, min{d | n : d ≥ √n}).
MathWorld ("Minimum-Surface Integral Box") lists uniqueness for k ≥ 3 as open, and
google-deepmind/formal-conjectures states it as `Arxiv.«2602.02349».minimum_surface_box_unique`
(category `research open`).

## The answer: no, in every dimension k ≥ 3

**k = 3.** Let n = 3 232 819 590 = 2 · 3 · 5 · 7³ · 11 · 13⁴. The two boxes

| box | edges | factorisations |
|---|---|---|
| B₁ | 1183 × 1617 × 1690 | (7·13²) × (3·7²·11) × (2·5·13²) |
| B₂ | 1274 × 1365 × 1859 | (2·7²·13) × (3·5·7·13) × (11·13²) |

both have volume n and half-surface ab + bc + ca = 6 644 911, and no box of volume n does better.
The next value is 6 670 937, attained only by 1183 × 1470 × 1859.

Scaling both boxes by 13 and by 13² gives further examples. n·13³ = 7 102 504 639 230 has the
two minimisers 15379 × 21021 × 21970 and 16562 × 17745 × 24167. n·13⁶ = 15 604 202 692 388 310
has the two minimisers 199927 × 273273 × 285610 and 215306 × 230685 × 314171.
These are the only ties among 13-smooth n ≤ 10¹⁸.

**Every k ≥ 3 (lifting).** Let q be a prime with q > M. Then the minimal (k+1)-dimensional boxes
of volume M·q are exactly the boxes (f, q), where f runs over the minimal k-dimensional boxes of
volume M. So a volume with two minimal k-boxes gives a volume with two minimal (k+1)-boxes.

*Proof.* Write hs(f) = Σᵢ Πⱼ≠ᵢ fⱼ and S_k(M) for its minimum over k-boxes of volume M. Then
hs(f, x) = Πf + x·hs(f).

Let g = (h, t) be a sorted (k+1)-box of volume Mq, with t the largest edge.

- If q divided an edge of h, that edge and t would both be ≥ q. Their product would be at least
  q² > Mq, which is impossible. So q | t; write t = qs, so that Πh · s = M.
- If s = 1, then h has volume M, and hs(g) = M + q·hs(h) ≥ M + q·S_k(M), with equality iff h is
  minimal.
- If s ≥ 2, multiply the largest edge of h by s. This gives a sorted k-box h′ of volume M, with
  hs(h′) ≤ s·hs(h) − (s − 1). Hence
  hs(g) = Πh + qs·hs(h) ≥ q(S_k(M) + 1) > M + q·S_k(M).

For k = 4: q = n + 1 = 3 232 819 591 is prime, and N = n·q = 10 451 122 504 720 587 690 has
exactly the two minimal boxes (1183, 1617, 1690, q) and (1274, 1365, 1859, q)
(`search/box/verify_k4.py` checks this independently).

## Why ties are rare, and where they hide

Write t = n^{1/3} and let the edges of a box be t + α, t + β, t + γ. Suppose two boxes have the
same volume and the same half-surface. Then their deviation polynomials satisfy
Δ(αβγ) = t²·Δ(α + β + γ), where Δ(α + β + γ) is a nonzero integer. So both boxes deviate from
the cube by at least about t^{2/3}.

Integers with many divisors near n^{1/3} have their minimiser much closer to the cube than that,
so they cannot tie. This is why a scan of all n ≤ 2·10⁷ finds 44 integers whose best two boxes
differ by 1, 75 that differ by 2, and so on, but none that differ by 0.

Ties need volumes whose divisors avoid the cube root. The family above does this: most of its
mass sits in a single prime power 13⁴. Its two minimal boxes deviate from n^{1/3} ≈ 1478 by
roughly 20%.

## Checks

| check | code | result |
|---|---|---|
| all divisor triples of n (two independent enumerations) | `search/box/verify_small.py` | exactly B₁, B₂ at 6 644 911 |
| same for n·13³ and n·13⁶ | `search/box/verify_small.py`, `verify_n16.py` | two minimisers each |
| k = 4 lift with q = n + 1 | `search/box/verify_k4.py` | exactly two minimisers |
| all 13-smooth n ≤ 10¹⁸ (958 453 values) | `search/box/smooth3.c` | only n, n·13³, n·13⁶ |
| all 23-smooth n ≤ 10¹⁴ | `search/box/smooth3.c` | only n, n·13³ |
| every n ≤ 3 232 819 590, all sorted triples | `search/box/exh3.c` | only n itself: the smallest example for k = 3 |
| gap between the best and second-best box, n ≤ 2·10⁷ | `search/box/gap3.c` | 0 never occurs |

## Lean

- `lean/Box/LowerBound.lean`: `Box.lower_bound` proves 6 644 911 ≤ ab + bc + ca whenever a ≤ b ≤ c
  and abc = n.
  - a ≤ 1478, and the non-divisors fail by `omega`.
  - For 70 of the 74 divisors a ≤ 1478, the inequality 4bc ≤ (b + c)² suffices.
  - For a ∈ {1274, 1365, 1430, 1470}, the b in a window just below √(bc) (1019 values in all)
    are checked one by one.
- `lean/Box/Counterexample.lean`: `Box.not_minimum_surface_box_unique` is the negation of
  formal-conjectures' `minimum_surface_box_unique`, stated with that file's definitions
  (`SideTuple`, `IsAdmissible`, `IsMinimizer`).
- `lean/Box/Lift.lean`: `Box.isMin_snoc`, the lifting lemma for every k.
- `lean/Box/AllDimensions.lean`: `Box.not_unique_of_three_le` proves that for every k ≥ 3 there
  is an n ≥ 1 with `¬ ∃! d : SideTuple n k, IsMinimizer d`.

All of them depend only on `propext`, `Classical.choice` and `Quot.sound`.
