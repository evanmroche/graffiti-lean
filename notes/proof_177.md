# Graffiti.pc Conjecture 177 is true: a proof

Author: theorist agent, 2026-12-08. The programs are in `search/c177/` of this repository.

**Conjecture 177** (Graffiti.pc; stated as open by DeLaViña and Waller, EJC 15 (2008) R33, where they
prove the version with +1). If G is a simple connected graph on n ≥ 2 vertices, then

    L(G) + b(G) ≥ 2 α(G) + σ(G).

* L(G) is the maximum number of leaves (vertices of degree 1) of a spanning tree of G. For n ≥ 3,
  L = n − γ_c, where γ_c is the connected domination number. L(K₂) = 2.
* b(G) is the maximum order of an induced bipartite subgraph.
* α(G) is the independence number.
* σ(G) = d₂ is the second entry of the degree sequence sorted so that d₁ ≤ d₂ ≤ … ≤ d_n.

**Result.** The conjecture is true. The proof below is short and elementary. It proves a stronger
statement, Theorem 8. For **every** independent set A with |A| ≥ 2, and every integer k ≥ 1 that is at
most the degree of every vertex of A except one, G has an explicit connected dominating set D with

    |D| ≤ |V∖A| + α(G − A) − k.

The conjecture follows when A is a maximum independent set and k = σ (Theorem 9).

Every lemma was tested by computer before it was proved. The exact construction in the proofs was run
and checked:

* for every independent A and every w on all connected graphs with n ≤ 9;
* for every maximum independent A, which is the conjecture case, on all 11.7 million connected graphs
  with n = 10;
* on 51.9 million random instances with up to 40 vertices.

See Section 4.

---

## 0. Notation and conventions

* G = (V, E) is a finite simple graph, and n = |V|.
* N(v) is the open neighbourhood, N[v] = N(v) ∪ {v}, and deg(v) = |N(v)|. For S ⊆ V,
  N(S) = ⋃_{s∈S} N(s).
* G[S] is the subgraph induced by S, and G − S = G[V∖S].
* A vertex set S is **connected** if S ≠ ∅ and G[S] is connected.
* comp(S) is the number of connected components of G[S].
* α(S) := α(G[S]), the largest size of an independent subset of S.
* D is a **connected dominating set (CDS)** if D is connected and every vertex outside D has a
  neighbour in D.
* A **leaf** of a tree is a vertex of degree 1.

Throughout, A is an independent set and **B := V∖A**. Because A is independent, every neighbour of a
vertex of A lies in B. This fact is used constantly, and is marked (⋄).

---

## 1. Four small lemmas

### Lemma 1 (a CDS gives a leafy spanning tree)

Let G be connected and let D be a CDS. Then G has a spanning tree in which every vertex of V∖D has
degree 1. Hence L(G) ≥ n − |D|.

*Proof.* G[D] is connected, so it has a spanning tree T_D. For each v ∉ D, choose p(v) ∈ N(v) ∩ D.
Let T = T_D + {v p(v) : v ∉ D}.

* T has (|D| − 1) + (n − |D|) = n − 1 edges.
* T is connected, because every v ∉ D is joined to T_D.

So T is a spanning tree. A vertex v ∉ D lies on exactly one edge of T, namely v p(v), because the
edges of T_D lie inside D. So v is a leaf of T. ∎

(For K₂ with D = {v}, the lemma gives L ≥ 1, which is consistent with the convention L(K₂) = 2. The
case α = 1 in Theorem 9 does not use Lemma 1.)

### Lemma 2 (bipartite number)

If A is independent and J ⊆ V∖A is independent, then G[A ∪ J] is bipartite, with parts A and J.
Hence b(G) ≥ |A| + α(G − A).

*Proof.* Every edge of G[A ∪ J] has one end in A and one end in J. Take J to be a maximum
independent set of G − A. ∎

### Lemma 3 (second smallest degree)

Let u ≠ v be vertices with deg(u) ≤ t and deg(v) ≤ t. Then σ(G) ≤ t.

In particular, let A be a set with |A| ≥ 2, and let w ∈ A have the smallest degree among the vertices
of A. Then deg(a) ≥ σ(G) for every a ∈ A∖{w}. If G is connected and n ≥ 2, then σ(G) ≥ 1.

*Proof.* At least two entries of the degree multiset are ≤ t, so the second smallest entry d₂ is
≤ t. For a ∈ A∖{w}, apply this with u = w, v = a and t = deg(a). If G is connected with n ≥ 2, no
vertex is isolated, so every d_i ≥ 1. ∎

### Lemma 4 (removing a farthest vertex)

Let H be a connected graph, let r ∈ V(H), and let z maximise dist_H(r, ·). If |V(H)| ≥ 2, then:

* z ≠ r;
* H − z is connected and contains r;
* z has a neighbour in V(H)∖{z}.

*Proof.* Because |V(H)| ≥ 2 and H is connected, some vertex has distance ≥ 1 from r. So
dist(r, z) ≥ 1, and z ≠ r.

Let v ≠ z and let P be a shortest r–v path. Every vertex of P other than v has distance < dist(r, v)
≤ dist(r, z) from r, so it is not z. Also v ≠ z. So P avoids z, and H − z is connected.

The vertex before z on a shortest r–z path is a neighbour of z. ∎

### Lemma 5 (adding connectors from A; this is the mechanism of EJC Theorem 3)

Let G be connected, A independent and B = V∖A. Let X ⊆ B be such that G − X is connected. Let D₀
satisfy B∖X ⊆ D₀ ⊆ V∖X and D₀ ≠ ∅. Then there is a connected set D with:

* D₀ ⊆ D ⊆ V∖X;
* D∖D₀ ⊆ A;
* |D| ≤ |D₀| + comp(D₀) − 1.

*Proof.* Induction on comp(D₀). If comp(D₀) = 1, take D = D₀.

Otherwise let C₁ be a component of G[D₀]. Then D₀∖C₁ ≠ ∅. Because G − X is connected, there is a
path in G − X from C₁ to D₀∖C₁. Let P = p₀p₁…p_m be a shortest such path, with p₀ ∈ C₁ and
p_m ∈ D₀∖C₁.

1. **The inner vertices avoid D₀.** Suppose some inner vertex p_i is in D₀. If p_i ∈ C₁, the path
   p_i…p_m is shorter. If p_i ∉ C₁, the path p₀…p_i is shorter. Both contradict the choice of P.
2. **The inner vertices are in A.** They lie in (V∖X)∖D₀ ⊆ (V∖X)∖(B∖X) = A∖X ⊆ A.
3. **m = 2.** If m = 1, then p₁ is adjacent to p₀ ∈ C₁, so p₁ ∈ C₁, which is false. So m ≥ 2. Two
   consecutive inner vertices would be adjacent vertices of A, which is impossible. So m = 2.

Let a = p₁ ∈ A. Then a is adjacent to C₁ and to the component that contains p₂. So
D₀′ = D₀ ∪ {a} satisfies comp(D₀′) ≤ comp(D₀) − 1, and still B∖X ⊆ D₀′ ⊆ V∖X.

By induction, there is a set D for D₀′ with

    |D| ≤ |D₀′| + comp(D₀′) − 1 ≤ (|D₀| + 1) + (comp(D₀) − 1) − 1. ∎

---

## 2. The key construction

**Setting (H).**

* G is connected.
* A is independent, with |A| ≥ 2, and B = V∖A.
* w ∈ A is a designated vertex.
* k ≥ 1 is an integer with deg(a) ≥ k for every a ∈ A∖{w}.

No condition is placed on deg(w).

For a ∈ A∖{w}, the vertex w is not in N[a], because w ≠ a and w is not adjacent to a. Let **K(a)** be
the vertex set of the component of G − N[a] that contains w.

### Lemma 6 (choice of a₀; the key claim)

In setting (H), choose a₀ ∈ A∖{w} with |K(a₀)| maximum. Let:

* N₀ = N(a₀);
* R = V∖N[a₀];
* K* = K(a₀), so that w ∈ K* ⊆ R;
* W = N₀ ∩ N(K*), the vertices of N₀ that have a neighbour in K*.

Then:

(a) N₀ ⊆ B, and |N₀| = deg(a₀) ≥ k.

(b) Every neighbour of a vertex of R lies in R ∪ N₀. There are no edges between two different
components of G[R].

(c) W ≠ ∅.

(d) **Key claim.** If a′ ∈ A ∩ R and a′ ∉ K*, then W ⊆ N(a′).

*Proof.*

(a) This follows from (⋄) and the fact that a₀ ≠ w.

(b) Let v ∈ R and let u be a neighbour of v. If u = a₀, then v ∈ N(a₀), which is false. So
u ∈ N₀ ∪ R. Two adjacent vertices of R are in the same component of G[R].

(c) G is connected and K* ≠ V, because a₀ ∉ K*. So some vertex u ∉ K* is adjacent to K*. By (b),
u ∉ R. Also u ≠ a₀, because K* ⊆ R contains no neighbour of a₀. So u ∈ N₀, and u ∈ W.

(d) Let C be the component of G[R] that contains a′. Then C ≠ K*. Note that a′ ≠ w, because w ∈ K*,
so a′ ∈ A∖{w}. By (b), N(a′) ⊆ C ∪ N₀.

Suppose some u ∈ W is not adjacent to a′. Then none of K*, u, a₀ lies in N[a′]:

* K* ∩ N[a′] = ∅, because a′ ∈ C, and N(a′) ⊆ C ∪ N₀ is disjoint from K*;
* u ≠ a′ and u ∉ N(a′);
* a₀ ≠ a′, and a₀ is not adjacent to a′, because both are in A.

The set K* ∪ {u, a₀} is connected: K* is connected, u has a neighbour in K*, and a₀ is adjacent to
u. It contains w. Hence K(a′) ⊇ K* ∪ {u, a₀}. Because u ∈ N₀ and a₀ are outside K*,

    |K(a′)| ≥ |K*| + 2 > |K(a₀)|.

This contradicts the choice of a₀. ∎

### Lemma 7 (k − 1 vertices of B can be left out)

In setting (H), let a₀, N₀, R, K* and W be as in Lemma 6. There is a set X ⊆ B with |X| = k − 1
such that:

* (i) G − X is connected;
* (ii) every x ∈ X∖N₀ has a neighbour in B∖X;
* (iii) w has a neighbour in B∖X;
* (iv) every a ∈ A∖{w} has a neighbour in B∖X.

*Construction.* Fix y* ∈ W, which exists by Lemma 6(c).

Call a component P of G[R] **pure** if P ⊆ B. K* is not pure, because w ∈ K*. For each pure
component P, make three choices:

* y_P ∈ N₀ with a neighbour in P. It exists by the argument of Lemma 6(c), applied to P.
* r_P ∈ P adjacent to y_P.
* z_P ∈ P with dist_{G[P]}(r_P, z_P) maximum. Then z_P = r_P exactly when |P| = 1.

Put:

* Y = {y*} ∪ {y_P : P pure} ⊆ N₀;
* Z = (N₀∖Y) ∪ {z_P : P pure}.

The two parts of Z are disjoint, because N₀ ∩ R = ∅. The z_P are distinct, because they lie in
disjoint components. Let p be the number of pure components. Then |Y| ≤ 1 + p, so

    |Z| ≥ (|N₀| − 1 − p) + p = |N₀| − 1 ≥ k − 1.

Also Z ⊆ B: N₀ ⊆ B by (a), and each pure P ⊆ B. Let **X be any subset of Z with |X| = k − 1**.

Two facts are used repeatedly:

* (F1) X ∩ Y = ∅. In particular y* ∉ X and every y_P ∉ X.
* (F2) X ∩ R ⊆ {z_P : P pure}. So X ∩ C = ∅ for every component C of G[R] that is not pure,
  including K*, and X ∩ P ⊆ {z_P} for every pure P.

*Proof of (i).* Every vertex v ∈ V∖X is joined to a₀ in G − X:

* v = a₀: trivial.
* v ∈ N₀∖X: v is adjacent to a₀.
* v ∈ K*: K* is connected and avoids X by (F2). y* ∈ W∖X by (F1), so y* has a neighbour in K*, and
  y* is adjacent to a₀.
* v ∈ C, where C ≠ K* is a component of G[R] that meets A: C is connected and avoids X by (F2). Take
  any a′ ∈ C ∩ A. By Lemma 6(d), a′ is adjacent to y* ∉ X, and y* is adjacent to a₀.
* v ∈ P∖{z_P}, where P is pure: then |P| ≥ 2. By Lemma 4 applied to H = G[P] and r = r_P, the set
  P∖{z_P} is connected and contains r_P. Also r_P is adjacent to y_P ∉ X, which is adjacent to a₀.

V = {a₀} ∪ N₀ ∪ R, and every component of G[R] other than K* either meets A or is pure. So these
cases cover V∖X.

*Proof of (ii).* By (F2), any x ∈ X∖N₀ is z_P for some pure P.

* If |P| = 1, then z_P = r_P is adjacent to y_P. y_P ∈ B∖X by (a) and (F1).
* If |P| ≥ 2, then by Lemma 4, z_P has a neighbour in P∖{z_P} ⊆ B, and this neighbour is not in X by
  (F2).

*Proof of (iii).* w ∈ K*.

* If |K*| ≥ 2, then w has a neighbour u in K*, because G[K*] is connected. u ∈ B by (⋄), and u ∉ X by
  (F2).
* If K* = {w}, then by (b) all neighbours of w lie in N₀, so W = N(w). Then y* ∈ N(w) ∩ (B∖X).

*Proof of (iv).* By (⋄), N(a) ⊆ B. Also |N(a)| ≥ k > k − 1 = |X|. ∎

**Remark.** The vertices of X are the leaves of the following spanning tree T of G:

* the star at a₀;
* a spanning tree of G[K*] hung from y*;
* a spanning tree of each non-pure component C ≠ K*, hung from y* through a vertex of C ∩ A;
* a BFS tree of each pure P from r_P, hung from y_P.

The leaves z_P have a parent in B, and the vertices of N₀∖Y have parent a₀.

---

## 3. Main theorem and the conjecture

### Theorem 8 (explicit connected dominating set)

In setting (H), G has a CDS D with

    |D| ≤ |B| + α(G[B]) − k.

So L(G) ≥ |A| − α(G − A) + k.

*Construction of D.*

1. Take a₀ and X from Lemmas 6 and 7.
2. Let X′ = {x ∈ X : N(x) ∩ (B∖X) = ∅}. By Lemma 7(ii), X′ ⊆ N₀ = N(a₀).
3. B∖X ≠ ∅, because |B| ≥ |N₀| ≥ k > |X|. Apply Lemma 5 with D₀ = B∖X. Call the result D₁. It is
   connected, B∖X ⊆ D₁ ⊆ V∖X, D₁∖(B∖X) ⊆ A, and |D₁| ≤ |B| − (k − 1) + c − 1, where
   **c := comp(B∖X)**.
4. Let D = D₁ ∪ {a₀} if X′ ≠ ∅, and D = D₁ if X′ = ∅.

*D is connected.* D₁ is connected. If a₀ was added, it has a neighbour in N₀∖X ⊆ B∖X ⊆ D₁, because
|N₀| > |X|.

*D dominates G.* Take v ∉ D. Since B∖X ⊆ D, either v ∈ X or v ∈ A.

* v ∈ X∖X′: v has a neighbour in B∖X ⊆ D, by the definition of X′.
* v ∈ X′: then a₀ ∈ D and v ∈ N(a₀).
* v ∈ A∖{w}: v has a neighbour in B∖X, by Lemma 7(iv).
* v = w: w has a neighbour in B∖X, by Lemma 7(iii).

*Size.* We have

    |D| ≤ |B| − k + c + [X′ ≠ ∅],

where [·] is 1 if the condition holds and 0 otherwise. Build an independent set I ⊆ B:

* one vertex from each component of G[B∖X], which gives c pairwise non-adjacent vertices;
* if X′ ≠ ∅, also one vertex x ∈ X′. Such an x has no neighbour in B∖X.

So I is independent in G[B], and c + [X′ ≠ ∅] = |I| ≤ α(G[B]). This gives
|D| ≤ |B| + α(G[B]) − k.

The last sentence of the theorem follows from Lemma 1 and |V| − |B| = |A|. ∎

### Theorem 9 (Graffiti.pc 177)

If G is connected with n ≥ 2, then L(G) + b(G) ≥ 2α(G) + σ(G).

*Proof.* Two cases.

*Case α(G) = 1.* G is complete, G = K_n, and σ = n − 1.

* If n ≥ 2, then b = 2, because K₂ is bipartite and every 3 vertices span a triangle.
* If n ≥ 3, the star at any vertex is a spanning tree with n − 1 leaves, so L ≥ n − 1. Then
  L + b ≥ n + 1 = 2·1 + (n − 1).
* If n = 2, then L(K₂) = 2, and L + b = 4 ≥ 3.

*Case α(G) ≥ 2.* Let A be a maximum independent set, so |A| = α ≥ 2. Let w ∈ A have the smallest
degree among the vertices of A, and let k = σ(G).

* By Lemma 3, k ≥ 1 and deg(a) ≥ k for every a ∈ A∖{w}. So setting (H) holds.
* By Theorem 8, L ≥ α − α(G − A) + σ.
* By Lemma 2, α(G − A) ≤ b − α.

Hence L ≥ 2α − b + σ. ∎

### Corollary (a stronger form)

For every independent set A with |A| ≥ 2 in a connected graph G,

    L(G) ≥ |A| − α(G − A) + d₂(A) ≥ |A| − α(G − A) + σ(G),

where d₂(A) is the second smallest degree among the vertices of A. Apply Theorem 8 with w the vertex
of smallest degree in A, and k = d₂(A).

The original conjecture is the case where A is a maximum independent set. Maximality of A is never
used in Theorem 8.

### Worked examples

**K₄ − e.** Vertices 0,1,2,3, with every edge except 01. Take A = {0,1}, w = 0, k = 2, B = {2,3}.

* K(1) = {0}, so a₀ = 1, N₀ = {2,3}, K* = {0} and W = {2,3}.
* y* = 2. There are no pure components, so Z = {3}, and X = {3}.
* 3 is adjacent to 2 ∈ B∖X, so X′ = ∅. Then D = B∖X = {2}, and
  |D| = 1 = |B| + α(G[B]) − k = 2 + 1 − 2.

The spanning tree is the star at 2, with 3 leaves. A forced A-hub would give only 2 leaves, which is
why the construction leaves vertices of B out rather than insisting on a₀ ∈ D.

**C₅.** The cycle 0-1-2-3-4-0. Take A = {1,3}, w = 3, k = 2, B = {0,2,4}.

* a₀ = 1 and N₀ = {0,2}. R = {3,4} is one component, and K* = {3,4}.
* W = {0,2}, y* = 0, Z = {2}, and X = {2}.
* 2 has no neighbour in B∖X = {0,4}, so X′ = {2} ⊆ N(1). Then D = {0,4} ∪ {1} = {0,1,4}.
* |D| = 3 = 3 + 2 − 2, which equals γ_c(C₅).

---

## 4. Computer verification

All programs are in `search/c177/`. The graph databases `db/conn_nXX.g6` hold all connected graphs on n
vertices; `search/graffiti/genall.c` generates them (run `./genall 10` in a folder that has a `db/` subfolder).

| Check | Program | Range | Result |
|---|---|---|---|
| Strengthening L ≥ \|A\| − α(G−A) + σ, for **every** independent A | `t2.c` (Q3) | all connected graphs, n ≤ 9 | 0 failures |
| Strengthening with d₂(A) (Corollary), \|A\| ≥ 2 | `t5.c` (S5) | n ≤ 9 | 0 failures |
| Exact construction of Lemmas 5–8, every independent A with \|A\| ≥ 2, every w ∈ A, k = min deg on A∖{w} | `verify_all.c` + `construct.h` | n ≤ 9: 20,237,539 triples (G, A, w) | 0 failures |
| Same construction, random graphs (4 density models, including planted dense-B and sparse-A graphs) | `randtest.c` | 6 ≤ n ≤ 40, 51,860,320 instances | 0 failures |
| Conjecture via the proof: every maximum independent A, w of minimum degree in A, k = σ; checks Lemma 3's premise, the construction, \|D\| ≤ bound, and n − \|D\| ≥ 2α − b + σ with exact b | `verify_conj.c` | **all 11,716,571 connected graphs with n = 10** (45,808,077 maximum independent sets), and all n ≤ 9 | 0 failures |
| Independent re-implementation in pure Python, sharing no code with the C programs. It recomputes γ_c, α, b and σ by brute force, rechecks the conjecture, and reruns the construction with every assertion. For n ≤ 6 it also checks L = n − γ_c by enumerating all spanning trees (Lemma 1). | `pycheck.py` | n ≤ 8: 573,872 (G, A, w) at n = 8 | all OK; same instance counts as the C code |

`construct.h` asserts each intermediate claim of the proof:

* Lemma 6(c): W ≠ ∅;
* Lemma 6(d): the key claim;
* every pure component has an attachment vertex;
* |Z| ≥ |N₀| − 1 ≥ k − 1, Z ⊆ B, and Y ⊆ N₀;
* Lemma 7(i)–(iv);
* X′ ⊆ N(a₀);
* comp(D₀) ≤ c, and the number of connectors is ≤ comp − 1 (Lemma 5);
* the explicit independent set I of Theorem 8;
* D is dominating and connected;
* |D| ≤ |B| + α(G[B]) − k.

How to reproduce, from inside `c177/`:

```
gcc -O2 -o verify_all verify_all.c && ./verify_all < db/conn_n09.g6
gcc -O2 -o verify_conj verify_conj.c && ./verify_conj < db/conn_n10.g6
gcc -O2 -o randtest randtest.c && ./randtest 1000000 7
python3 -I pycheck.py db/conn_n08.g6 0
```

Strengthenings that were tested and are **false**. They show which hypotheses the proof needs.

* α(G − A) cannot be replaced by the independent domination number or the domination number of
  G − A (`t3.c`, R1/R2). The smallest counterexample is `DNw` on 5 vertices: A = {0,1}, G − A is the path
  3-2-4, and 0 and 1 are adjacent to {3,4} and {2,3,4}.
* α(G − A) cannot be replaced by comp(G − A) (R3).
* σ cannot be replaced by Δ or by max_{a∈A} deg(a) (`t4.c`).
* One cannot always find a CDS containing a prescribed vertex of A of degree ≥ k (`t6.c`). K₄ − e is
  a counterexample. This is why D is built as B∖X plus connectors, not as a tree grown from a₀.
* In Lemma 6, a₀ cannot be an arbitrary vertex of A (`t9.c`). The extremal choice "maximise
  |K(a)|" is needed. The construction breaks down when deg(w) < k if a₀ instead maximises the largest
  component of G − N[a] over A∖{w} (`cons5.c`, `cons5b.c`, `cons5c.c`). The component that contains w is the right one to maximise.

---

## 5. Notes for the Lean formalisation

**Statement.** The cleanest formal target is Theorem 8:

    ∃ D, IsConnectedDominating D ∧ D.card + k ≤ (Aᶜ).card + α(G.induce Aᶜ).

Theorem 9 then follows from Lemmas 1–3. If the formal L(G) is defined through γ_c, Lemma 1 is not
needed. Otherwise Lemma 1 is the usual "spanning tree of G[D] plus pendant edges" argument. It does
not need the n ≥ 3 convention.

**All objects are finite and decidable.** Suggested encodings:

* **K(a)** = {v | (G.induce (N[a])ᶜ).Reachable w v}, the vertices reachable from w in G − N[a].
  The maximiser a₀ comes from `Finset.exists_max_image` on A.erase w.
* **Components of G[R]**: the classes of `(G.induce R).Reachable`, or
  `(G.induce R).ConnectedComponent`. Only three facts are used:
  * a component is connected;
  * there are no edges between distinct components (Lemma 6(b));
  * every component meets A, or is ⊆ B.
* **Pure components** need three choices each: y_P, r_P and z_P. Use `Classical.choose` on the
  component. The injectivity of P ↦ z_P comes from z_P ∈ P and disjointness.
* **Lemma 4**: z is the argmax of `(G.induce P).dist r`. Alternatively, use any lemma that says a
  connected graph with ≥ 2 vertices has a non-cut vertex different from a given vertex. The proof
  above uses only shortest paths.
* **Lemma 5**: strong induction on comp(D₀), or on |V∖X∖D₀|. The only graph fact needed is a
  shortest path in G − X between a component and its complement. A cheaper alternative: let D be a
  minimum-cardinality connected set with D₀ ⊆ D ⊆ V∖X, which exists because V∖X is one such set.
  Then show |D∖D₀| ≤ comp(D₀) − 1 by the same path argument.
* **The count in Theorem 8**: |I| = c + [X′ ≠ ∅] uses one representative per component of
  G[B∖X]. Representatives of different components are non-adjacent. The extra x ∈ X′ has no
  neighbour in B∖X.

**Places where an off-by-one or an edge case can hide.**

* In Lemma 7, X is **any** (k − 1)-subset of Z. Facts (F1) and (F2) are the only properties of X
  that are used, and both hold for every subset of Z. So use `Finset.exists_subset_card_eq`.
* k ≥ 1 is needed so that k − 1 is a natural number with k − 1 < k. When k = 1, X = ∅ and the
  argument becomes EJC Theorem 3.
* |A| ≥ 2 is needed only to have a₀ ≠ w. The case α = 1 (complete graphs) is handled separately in
  Theorem 9.
* B∖X ≠ ∅ follows from |N₀| ≥ k > |X|. Lemma 5 needs D₀ ≠ ∅.
* σ is d₂ of the sorted degree list. Only Lemma 3's statement about it is used: if two distinct
  vertices have degree ≤ t, then σ ≤ t.

**Dependency order:** Lemma 3, Lemma 2, Lemma 4, Lemma 5, Lemma 6, Lemma 7, Theorem 8, Lemma 1,
Theorem 9.
