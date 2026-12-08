# Scout report: WOWII conjectures that a finite graph disproves

Date: 2026-12-08. Author: scout agent. Source files: `search/scout/` of this repository (data files and logs are not included).

## TL;DR

The scan disproved four WOWII conjectures that the live register lists as **open** with no pending review.
For each one, a C implementation and an independent pure-Python implementation agree on every value, and a Lean file
proves that the stated conjecture is false. All four Lean files compile with `lake env lean`; `#print axioms` shows
only `propext, Classical.choice, Quot.sound` (no `sorryAx`, no `native_decide`).

| WOWII | Statement (live register, Dec 2026) | Smallest counterexample | Lean file (compile time) |
|---|---|---|---|
| **402** (Jan 2010) | γ₂ ≤ 2[isolates(G[A_δ]) + \|{v : \|N(v) ∩ A_Δ\| = 1}\| + γ_t] | n = 11, none on ≤ 10 vertices (γ₂ = 5 > 4) | `lean/WOWIIDisproofs/Wowii402.lean` (15 s, `decide +kernel` over 2048 subsets) |
| **444** (Jan 2012) | α₂(G) ≤ n − FLOOR[dd(K₄(v))/2] | n = 11, none on ≤ 10 vertices (α₂ = 7 > 6) | `lean/WOWIIDisproofs/Wowii444.lean` (10 s, `decide`) |
| **425d** (Jan 2012) | i(G) ≤ \|T_min(G)\| + Σ K₄(v) + γ(G[V−N(P)]) | n = 11, none on ≤ 10 vertices under the set reading (i = 4 > 3); breaks both readings | `lean/WOWIIDisproofs/Wowii425d.lean` (39 s, both readings) |
| **401b** (Jan 2010) | γ₂ ≤ FLOOR[3·Tdist_max / freq[T_max(v)]] | K_{1,5}, n = 6 (γ₂ = 5 > 4); every K_{1,k} with k ≥ 5, K_{4,4}, K_{5,5} | `lean/WOWIIDisproofs/Wowii401b.lean` (3 s, `decide`) |

* **402 and 444 are the more substantial targets.** No connected graph on up to 10 vertices breaks them (all
  11,716,571 checked). The counterexamples were found by extending tight 10-vertex graphs by one vertex.
  401b falls to a 6-vertex star.
* **425d** is ambiguous: |T_min(G)| can mean the number of vertices attaining T_min, or the value T_min. Graphs on
  6 vertices already break the value reading. The set reading survives on ≤ 10 vertices, and the n = 11
  counterexample breaks both. The Lean file proves both readings false.
* None of these four appears in any google-deepmind/formal-conjectures issue or PR (a full scan of 354 WOWII/Graffiti
  issues and PRs). Web searches found nothing. The live register JSON (fetched today; its index says last updated
  2 Dec 2026) lists all four as `open` with `substatus: null`, meaning nothing pending review.
* Further conjectures are false **as literally stated** on tiny standard graphs (K3, P3, P4, K4, the bull, the paw):
  382b, 398, 399a, 412f, 413a, 413b, 415a, 415b, 415c, 432a, 434c (second clause), 435, 448b. These are almost
  certainly transcription errors on the page. The register owner has marked earlier errors of this kind as false
  (341, 374, 375, 378: "it must be a transcription error ... I will simply mark it false"). They are not notable.
  See section (c).
* Everything else that is open with no pending review and has an unambiguous statement survived. Coverage: all
  connected graphs on ≤ 10 vertices; one-vertex extensions of tight 10-vertex graphs (7.7 M graphs on 11 vertices);
  and, for the tree conjectures, all trees on ≤ 22 vertices. See section (b).
* **WOWII 133, dense regime: no counterexample found** (section "133 dense search" at the end).
  * Exhaustive generation covered every connected C4-free graph with path ≤ 6 on ≤ 17 vertices and with path ≤ 7
    on ≤ 15 vertices. In these classes lavg never beats Petersen's 3 by more than 0.08.
  * Dense algebraic and random C4-free graphs miss by 3 to 13. The odd graph O₄ has score −13.
* **The status data the team used was stale.** The live register at
  `https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json` has 526 entries and
  uses lettered ids (382b, 401b, …), which the July snapshot parse (`wowii_entries.json`) dropped. 140 entries are
  open; 63 of those are `pendingreview`. (We kept local copies; they are not included.)

---

## (a) Disproved conjectures

Shared definitions, taken from the register's definitions JSON. The statements use the numbered definitions given
for each entry.

* def 90, 2-domination: D is 2-dominating if every vertex is in D or adjacent to at least 2 vertices of D;
  γ₂ = min |D|.
* def 94, total domination: every vertex, including those in D, has a neighbour in D; γ_t = min |D|.
* def 118, k-independence: S is k-independent if Δ(G[S]) ≤ k−1; α₂ = max |S| with Δ(G[S]) ≤ 1.
* def 79: Tdist(v) = Σ_w dist(v,w); Tdist_max is the maximum over v.
* def 51: T(v) = number of triangles containing v; T_max = max_v T(v); freq[T_max(v)] = #{v : T(v) = T_max}.
* def 115: isolates(H) = number of degree-0 vertices of H. def 100: G[S] = induced subgraph.
* A_δ / A_Δ = vertices of minimum / maximum degree.
* K₄(v) = number of K₄ subgraphs containing v. dd(·) = number of distinct values.

Implementations used for every number below:

* Implementation A: C, bitset subset enumeration (`search/scout/ginv.h`, `search/scout/screen2.c`). It was cross-checked against
  a second C branch-and-bound implementation (`search/scout/big.h`) on all 12,111 connected graphs with n ≤ 8, with 0
  mismatches.
* Implementation B: pure Python using `itertools.combinations` and BFS (`search/scout/pyinv.py`; scripts
  `search/scout/verify_new.py` and `search/scout/verify_lit.py`).
* The Lean files use their own first-principles definitions, and the kernel evaluates them.

### WOWII 402: DISPROVED (n = 11)

Statement (register): *Let G be a connected graph on n > 2 vertices. Then
γ₂ ≤ 2[isolates(G[A_δ]) + |{v : |N(v) ∩ A_Δ| = 1}| + γ_t], where A_δ is the set of vertices of minimum degree
and A_Δ is the set of maximum degree vertices.* Definitions 90, 94, 100, 46, 123.

Counterexample: n = 11, m = 21, graph6 `J@HCE?^Fv@_`. Edges:
```
(0,6) (0,7) (0,10) (1,5) (1,7) (1,10) (2,3) (2,4) (2,10) (3,8) (3,9) (4,8) (4,9) (5,8) (5,9)
(6,8) (6,9) (7,8) (7,9) (8,10) (9,10)
```

| Quantity | Value | Implementation A (C) | Implementation B (Python) |
|---|---|---|---|
| Degrees | (3,3,3,3,3,3,3,4,6,6,5) | yes | yes |
| A_δ | {0,…,6} | yes | yes |
| A_Δ | {8,9} | yes | yes |
| isolates(G[A_δ]) | 0 | 0 | 0 |
| \|{v : \|N(v) ∩ A_Δ\| = 1}\| | 0 | 0 | 0 |
| γ_t | 2, e.g. {8,10} | 2 | 2 |
| Right-hand side | 2·(0+0+2) = 4 | 4 | 4 |
| γ₂ | 5 | 5 | 5 |

The inequality fails by 1.

* Exhaustive check: 0 counterexamples among all connected graphs on ≤ 10 vertices.
* Among 7.7 M one-vertex extensions of tight 10-vertex graphs, 48 violate the inequality (30 distinct graphs are saved
  in `v402.txt` (not included)).
* The sparsest one is shown above.
* Lean: `lean/WOWIIDisproofs/Wowii402.lean`, theorem `Wowii402.not_conjecture402 : ¬ Conjecture402`.
  * `Conjecture402` quantifies over every finite type V and every connected G on more than 2 vertices.
  * γ₂ and γ_t are `sInf` over the cardinalities of 2-dominating and total dominating sets.
  * A_δ and A_Δ are defined by degree comparison.
  * The proof shows γ₂ ≥ 5 with `decide +kernel` over all 2048 subsets, γ_t ≤ 2 with the witness {8,10}, and the
    other two terms equal 0 with `decide`.
  * Axioms: `[propext, Classical.choice, Quot.sound]`.

### WOWII 444: DISPROVED (n = 11)

Statement (register): *Let G be a connected graph on n > 3 vertices. Then α₂(G) ≤ n − FLOOR[dd(K₄(v))/2], where
dd(K₄(v)) is the number of distinct values that appear in the sequence of the number of K₄ incident to a vertex.*
Definition 118.

Counterexample: n = 11, m = 28, graph6 `J?C_y}n^yB_`. Edges:
```
(0,8) (1,7) (1,9) (1,10) (2,5) (2,8) (2,9) (3,4) (3,6) (3,7) (3,9) (4,6) (4,7) (4,8) (4,9)
(5,6) (5,7) (5,8) (5,9) (6,7) (6,8) (6,9) (7,8) (7,9) (7,10) (8,9) (8,10) (9,10)
```

| Quantity | Value | Implementation A (C) | Implementation B (Python) |
|---|---|---|---|
| K₄(v), v = 0..10 | (0,1,1,4,7,5,10,12,9,13,2) | yes | yes |
| dd | 10 | 10 | 10 |
| Right-hand side | 11 − ⌊10/2⌋ = 6 | 6 | 6 |
| α₂ | 7, witness {0,1,2,3,4,5,10} (induced edges 3-4, 2-5, 1-10; vertex 0 isolated) | 7 | 7 |

* Exhaustive check: 0 counterexamples on ≤ 10 vertices. Among the 11-vertex extensions there are 42 violators,
  all saved in `v444.txt` (not included).
* Lean: `lean/WOWIIDisproofs/Wowii444.lean`, theorem `Wowii444.not_conjecture444`.
  * α₂ is the `sSup` of the cardinalities of 2-independent sets.
  * K₄(v) counts 4-cliques among the 4-subsets of V that contain v.
  * dd is the cardinality of the image.
  * `FLOOR[dd/2]` is ℕ division; since dd ≤ n the subtraction does not truncate.
  * The proof uses a witness set for α₂ ≥ 7 and `decide` for dd = 10.
  * Axioms: `[propext, Classical.choice, Quot.sound]`.

### WOWII 401b: DISPROVED (n = 6; fallback)

Statement (register): *Let G be a connected graph on n > 2 vertices. Then
γ₂ ≤ FLOOR[3·Tdist_max / freq[T_max(v)]].* Definitions 90, 79, 51.

Counterexample: the star K_{1,5}. Implementation A labels it graph6 `E?Bw`, with centre 5 and edges 0-5, 1-5, 2-5,
3-5, 4-5. Implementation B and the Lean file use centre 0.

| Quantity | Value | Implementation A (C) | Implementation B (Python) |
|---|---|---|---|
| Tdist | centre 5, leaves 1 + 2·4 = 9 | yes | yes |
| Tdist_max | 9 | 9 | 9 |
| T(v) | 0 for every v | yes | yes |
| T_max | 0 | 0 | 0 |
| freq[T_max(v)] | 6 | 6 | 6 |
| Right-hand side | ⌊27/6⌋ = 4 | 4 | 4 |
| γ₂ | 5 (each leaf must be in D) | 5 | 5 |

* γ₂ was computed three times: subset enumeration in C, branch and bound in C, and brute force in Python.
* Further counterexamples:
  * K_{1,k} for every k ≥ 5: γ₂ = k while the right-hand side is ⌊3(2k−1)/(k+1)⌋ ≤ 5, so the gap is unbounded.
  * K_{4,4} (graph6 `G?~vf_`): γ₂ = 4, Tdist ≡ 10, freq = 8, right-hand side 3.
  * K_{5,5}.
  * A 4-regular 8-vertex graph, graph6 `GJem^_`.
* 77 counterexamples on 10 vertices.
* Lean: `lean/WOWIIDisproofs/Wowii401b.lean`, theorem `Wowii401b.not_conjecture401b`.
  * Distances use Mathlib's `SimpleGraph.dist`; the proof derives them for the star (`dist_eq_one_iff_adj` plus a
    length-2 walk).
  * The floor is `Int.floor` in ℝ.
  * γ₂ ≥ 5 is proved by `decide` over all 64 subsets.
  * Axioms: `[propext, Classical.choice, Quot.sound]`.

### WOWII 425d: DISPROVED under both readings (n = 11)

Statement: *Let G be a connected graph on n > 3 vertices and P the set of pendants of G and K₄(v) the number of
K₄ subgraphs incident to v. Then i(G) ≤ |T_min(G)| + sum of K₄(v) + γ(G[V − N(P)]).*

Two readings of |T_min(G)| are possible: the number of vertices attaining T_min, or the value T_min. Graphs on 6
vertices already break the value reading. The set reading survives on ≤ 10 vertices.

Counterexample: graph6 `J????C|rnb_`, n = 11, m = 19. Edges:
```
(0,9) (0,10) (1,9) (1,10) (2,8) (2,10) (3,8) (3,10) (4,8) (4,9) (5,8) (5,9) (6,7) (6,9) (7,8) (7,10)
(8,9) (8,10) (9,10)
```

* T = (1,1,1,1,1,1,0,1,6,5,6), so T_min = 0 and |{v : T(v) = T_min}| = 1.
* There is no K₄, and there are no pendants.
* γ(G) = 2.
* Right-hand side: 3 under the set reading, 2 under the value reading.
* i(G) = 4.

Both implementations agree. There are 2602 violators among the 11-vertex extensions (`v425.txt` (not included)). Lean: `lean/WOWIIDisproofs/Wowii425d.lean` proves both `¬ Conjecture425d_set` and `¬ Conjecture425d_val`.

* i ≥ 4 is proved by `decide +kernel` over all 2048 subsets.
* γ(G[V−N(P)]) ≤ 2 uses the witness {8,9}; N(P) = ∅ because there are no pendants.
* The remaining facts are proved by `decide`: \|T_min set\| = 1, T_min = 0, Σ K₄ = 0.
* Axioms: `[propext, Classical.choice, Quot.sound]`.

## (b) Screened, no counterexample found

Interpretations follow the live register text with overlines kept. Several statements are about the complement Ḡ:
281, 287, 302, 304, 305, 308, 316–318, 322–325, 328, 342–344. The July text extraction lost those overlines.

Coverage codes:

* **E10**: every connected graph on ≤ 10 vertices (11,716,571 at n = 10; counts match OEIS A001349).
* **X11**: plus all one-vertex extensions of up to 250 tight 10-vertex graphs per conjecture (7.7 M graphs on
  11 vertices).
* **T22**: all trees on ≤ 22 vertices (5,623,756 at n = 22; counts match A000055).

| WOWII | Coverage | Minimum slack (0 = equality occurs) |
|---|---|---|
| 180 Ls+b ≥ 1+α+max disteven | E10, X11 | 0 |
| 186 Ls+b ≥ \|N(C(G²))\| + 2 ecc(C(G²)), N and ecc taken in G² | E10, X11 | 0 |
| 190 (Ls+1)/2 ≤ σ ⇒ Hamiltonian path | E10, X11 | — |
| 213 2+lowmed(Ḡ) ≤ γ₂(Ḡ) ⇒ Hamiltonian path | E10, X11 | — |
| 232 γt ≥ (rad+ecc(B))/2 | E10, X11 | 0 |
| 247 regular ⇒ γt ≥ 2p | E10, X11 | 0 |
| 267 girth ≥ 5 (with a cycle) ⇒ γt ≥ ⌈distavg(A,V)⌉ | E10, X11 | 0 |
| 281 γt ≤ freq λmin(Ḡ) + μ(G) | E10, X11 | 0 |
| 287 γt ≤ k_HH + μ(Ḡ) | E10, X11 | 0 |
| 298 γt ≤ A + χ_C4 | E10, X11, T22 | 0 |
| 299 γt ≤ A + \|D₂\| | E10, X11, T22 | 0 |
| 302 γt ≤ min disteven + freq λmax(Ḡ) | E10, X11 | 0 |
| 305 γt ≤ ⌈(2/3) max_{e∈E(Ḡ)} \|N_Ḡ(e)\|⌉ | E10, X11 | 0 |
| 308 γt ≤ (maxine + min_{e∈E(Ḡ)} \|N_Ḡ(e)\|)/2 | E10, X11 | 0 |
| 318, 320, 324, 325 (sufficient conditions for well totally dominated) | E10, X11 | — |
| 241, 242, 342, 343 (trees; 342 and 343 use A(T̄)) | T22 | 0 |
| 384b, 392b, 392d, 392f, 393b, 393c, 394, 399b (to n = 8 only), 399c, 401a | E10, X11 | 0 |
| 389a with quartile index ⌈n/4⌉ | E10, X11 | 2 |
| 418b, 418c (I_c read as the independence core), 422b, 422c, 425e (set reading), 432b, 434c (first clause), 434d, 434e | E10, X11 | 0 |
| 436c, 446, 448a, 449 | E10, X11 | 0 |

Readings that do fail, or that the register does not settle:

* **186 with N and ecc taken in G** fails at n = 8 (e.g. `GHQK_{`). The G² reading is tight on the same graphs.
* **389a with quartile index ⌊n/4⌋** fails at n = 11 (72 graphs). With index ⌈n/4⌉ it holds.
* **435 read as SW(Ḡ) + 1** holds through X11. The literal reading fails on P4 (section (c)).

How close 190 gets: on non-traceable graphs, (Ls+1)/2 − σ ≥ 1/2 for every graph with n ≤ 9. Equality to 1/2 is
common, but 0 is never reached.

## (c) Literally false on tiny standard graphs (probable transcription errors)

All of these were confirmed by implementation B (`search/scout/verify_lit.py`). None has GitHub activity, and all are
open/None in the register.

| WOWII | Graph | Left side vs right side |
|---|---|---|
| 382b γ₂ ≤ −1 + α(δ + \|A₁\|) | K3 (the only failure on ≤ 10 vertices; a boundary case) | γ₂ = 2 > 1 |
| 399a γ₂ ≤ WP(Ḡ) + ⌊α(G[C])/2⌋ | K3 | γ₂ = 2 > 1; fails on hundreds of graphs |
| 398 | bull graph `DBk` | γ₂ = 3 > 2 |
| 412f \|H\| ≥ μ(G[V−N(P)]) | K3 | \|H\| = 0 < 1 |
| 413b | P3 | \|H\| = 2 < 3 |
| 413a | `DL{` | 0 < 2 |
| 415a | `DNw` | 0 < 2 |
| 415b | `DL{` | 0 < 2 |
| 415c | `DL{` | 0 < 2 |
| 432a i ≤ A + min(de−do) | paw | i = 1 > 0 |
| 434c, second clause | P4 | i = 2 > 1 |
| 435 (literal SW) | P4 | α₂ = 3 > 2 |
| 448b | K4 | α₂ = 2 > 1 |

## Methods and files (sources in `search/scout/`; `genall.c` is in `search/graffiti/`; data files are not included)

* `genall.c`: canonical vertex-extension generator for all connected graphs; output in `db/conn_nXX.g6` up to n = 10.
* `gentree.c`: free trees by leaf addition with AHU canonical forms; output in `db/tree_nXX.g6` up to n = 22.
* `screen2.c` (with `ginv.h`): about 70 conjecture checks, with violation logs in `viol2/` and tight-graph dumps in
  `tight/`.
* `treescreen.c`: tree conjectures, using a tree dynamic program for γt. It agrees with brute force on all 199 trees
  with n ≤ 10.
* `ext.c`: one-vertex extensions.
* `big.h`: branch and bound for γt, γ₂ and γc (n ≤ 32).
* `sa.c`: simulated annealing.
* `pyinv.py`: implementation B.
* `web/`: live register JSON, a 2-domination paper (DeLaViña et al.), and the GitHub issue dump in
  `gh/all_items.json`.

## 133 dense search (lead's second request)

Goal: a connected C4-free graph with rad + lavg > path in the regime lavg > max(3, rad − 1), which
`proof_B.md` leaves open. **No counterexample was found.** Everything I tried says the dense regime has a lot
of slack. The near-tight graphs are all small: Petersen, C5, C6, K2, K3, stars and double stars, which score
−2/n, and theta graphs, which score just below 0. All scores below are max(rad + lavg − path); a positive score
would be a counterexample.

### 1. Exhaustive search of hereditary classes (strongest evidence)

Fix K. The class "connected, C4-free, no induced path on K vertices" (path ≤ K − 1) is closed under taking
connected induced subgraphs. Every connected graph has a vertex whose deletion leaves it connected, so
canonical one-vertex extension generates the whole class up to isomorphism. Code: `search/scout/genPk.c`.

A counterexample with path = p and radius r needs lavg > p − r, and p ≥ 2r − 1 (Chung). So:

* p ≤ 5 needs lavg > 3.
* p = 6 needs lavg > 4 (r = 2) or lavg > 3 (r = 3).
* p = 7 needs lavg > 4 (r = 3) or lavg > 5 (r = 2). With r = 4, p = 7 = 2r − 1 is the Chung-extremal case, where
  the database maximum is lavg = 2.

| Class | n range | #graphs at the largest n | Max lavg over the class | Max score |
|---|---|---|---|---|
| path ≤ 5 (K = 6) | 3–16 | 15,548 | **3.000, Petersen only (n = 10)**; ≤ 2.182 for every n = 11..16, decreasing | 0 (Petersen, C5, K3); < 0 for n ≥ 11 |
| path ≤ 6 (K = 7) | 3–17 | 390,912 | **3.000 (Petersen)**; 2.909, 2.833, 2.769, 2.714, 2.667, 2.625, 2.706 for n = 11..17 | 0 at n ≤ 10; −2/n for n ≥ 11 |
| path ≤ 7 (K = 8) | 3–15 | 995,488 | 3.077 (n = 13), 3.000 (n = 14), 2.933 (n = 15) | 0 at n ≤ 10; −2/n for n ≥ 11 |

Logs: `genP7.log` (not included), `genP7b.log` (not included), `genP8.log` (not included).

What the table shows:

* With path ≤ 6, lavg never exceeds 3 for n ≤ 17.
* With path ≤ 7, lavg stays near 3, far below the 4 that a counterexample needs.
* The best score in every class is exactly the stars and double stars at −2/n (graph6 like `O?????…N~~`).
* So a counterexample with path ≤ 6 needs n ≥ 18, and one with path = 7 needs n ≥ 16. It would also have to be much
  denser than anything in these classes so far.

### 2. Algebraic and structured dense C4-free graphs (computed with `search/inv.h`)

| Graph | n | rad | lavg | path | Score |
|---|---|---|---|---|---|
| Odd graph O₄ = KG(7,3) (4-regular, girth 6, Petersen-like) | 35 | 3 | 4.000 | 20 | **−13** |
| Random greedy C4-free, max degree 4, girth 5, best of 40 | 16 | 3 | 3.375 | 9 | −2.6 |
| Same family | 20 | 3 | 3.70 | 12 | −5.3 |
| Same family | 24 | 3 | 4.00 | 15 | −8.0 |
| Random greedy C4-free with triangles, max degree 5 | 16 | 3 | 2.88 | 10 | −4.1 |
| Same family | 20 | 3 | 3.25 | 12 | −5.8 |
| Same family | 24 | 3 | 3.58 | 14 | −7.4 |

Earlier team results (BRIEFING, theorist B), for comparison: polarity graphs ER_q, Hoffman–Singleton
(path 20 against a bound of 9), Heawood, and Inc PG(2,3) (n = 26, lavg 4, p − r = 8). Cubic cages (McGee,
Tutte–Coxeter, …) have lavg ≤ 3, so Theorem 1 already covers them.

### 3. Simulated annealing over C4-free graphs

`search/scout/sa133.c` keeps every move C4-free: an edge is added only if no edge joins N(u) and N(v). The objective is
rad + lavg − path. On n = 10 it settles on double stars at −2/n and does not reach Petersen. The local search is
dominated by star-like optima, so I stopped using it in favour of the exhaustive class generation above.

### Conclusion for 133

* There is no counterexample with path ≤ 6 on ≤ 17 vertices, and none with path ≤ 7 on ≤ 15 vertices.
* In both classes the maximum lavg is attained by Petersen (or is about 3) and then decreases with n.
* Dense algebraic graphs miss by 8 to 13.
* This supports the theorists' view that 133 is true, and it suggests a provable intermediate statement:
  every connected C4-free graph with path ≤ 6 has lavg ≤ 3, with equality only for Petersen (verified for n ≤ 17). That statement would
  cover S(2,5), S(2,6) and S(3,6) in theorist B's level table.

