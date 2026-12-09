# Finite weak central groupoids: partial results

Status: **open**. These notes record what I proved and what I checked by computer while working on
the question below. They do not settle it.

## The question

A *weak central groupoid* is a magma satisfying

    E1485:   x = (y·x)·(x·(z·y)).

Bolan et al., *The Equational Theories Project* (arXiv:2512.07087), §14, future direction (7):

> Are all finite weak central groupoids, namely magmas obeying x ≃ (y⋄x)⋄(x⋄(z⋄y)) (E1485),
> necessarily of size n² or 2n²?

Knuth (1970) proved that every finite *central* groupoid ((xy)(yz) = y) has square order. The
2-element model T (0·0 = 1, all other products 0) and its powers show that 2n² occurs.

## Notation

Fix a finite model M with N = |M|.

- O(x) = xM is the out-neighbourhood of x, and I(x) = Mx is its in-neighbourhood.
- x → y means y ∈ O(x).
- L_x(t) = xt and R_x(t) = tx are left and right multiplication.

## Proved results

**Lemma 0 (dual law).** E1485 implies x = ((y·z)·x)·(x·y) (E2162).
*Proof.* Every z is a product, z = (b z)(z(a b)) = Z·Y with Z = bz and Y = z(ab). Hence
y = (Y y)(y(ZY)) = (Yy)(yz), so y ∈ M·(yz). Pick w with w(yz) = y and apply E1485 with
(x, y, z) := (x, yz, w). ∎

**Lemma 1 (Lemma 12.2 of the blueprint).** x → y if and only if x ∈ I(y).

**Lemma 2 (fibres of L).** L_{yx}⁻¹(x) = x·I(y). Dually, R_{yx}⁻¹(y) = O(x)·y.
*Proof.*
- (⊇) is E1485.
- (⊆) Let (yx)t = x. By Lemma 1, y ∈ I(yx), so there is Z with Z(yx) = y.
- E1485 with (x, y, z) := (t, yx, Z) gives t = ((yx)t)(t(Z(yx))) = x(ty) ∈ x·I(y). ∎

This also gives the *rotation identity*: (yv)b = v ⟺ v(by) = b.

**Lemma 3 (common neighbour).** If a, a′ ∈ I(m), then there is b with ab = a′b = m.
*Proof.*
- Write a = ym and choose x₀ with a′x₀ = m. Put t = x₀y and b = mt.
- Then ab = (ym)(m(x₀y)) = m by E1485.
- Since t ∈ O(x₀), E2162 gives (ta′)(a′x₀) = a′, that is, a′ = (ta′)m with ta′ ∈ O(t).
- E2162 again gives ((ta′)m)(mt) = m, that is, a′b = m. ∎

**Theorem 4 (degree uniformity).** For every m ∈ M we have |O(m)| = |I(m)| =: d(m). Every fibre
of L_m over O(m), and every fibre of R_m over I(m), has exactly N/d(m) elements. In particular
d(m) divides N.

*Proof.*
- For an edge e = (u, v), let α(e) = |L_u⁻¹(v)| and β(e) = |R_v⁻¹(u)|.
- If ab = m, Lemma 2 identifies L_m⁻¹(b) with b·I(a′) for any a′ with a′b = m. The maps
  t ↦ ta′ and s ↦ bs are mutually inverse bijections between b·I(a′) and O(b)·a′ (Bhavik
  Mehta's observation, which follows from Lemma 2 and its dual). Hence β(a, m) = α(m, b) whenever
  ab = m.
- By Lemma 3 any two a, a′ ∈ I(m) have a common b. So all β(·, m) are equal, and so are all
  α(m, ·); call the common value c(m).
- Finally, N = Σ_{b ∈ O(m)} α(m, b) = c(m)·|O(m)| and N = Σ_{a ∈ I(m)} β(a, m) = c(m)·|I(m)|. ∎

**Corollary 5.** For every edge u → v we have L_u⁻¹(v) ⊆ O(v), hence d(u)·d(v) ≥ N. Equality
holds exactly when every 2-path u → v → w is the good path from u to w ("tight" edges).

**Proposition 6 (a family of models).** Let B be a finite Boolean algebra and β an automorphism.
The operation x·y = ¬(β⁻¹x ∧ βy) satisfies E1485 if and only if β⁵ = 1.
- β = 1 gives the powers of T.
- β a 5-cycle on 5 atoms gives the 32-element twisted model of the blueprint (ch. 12).

*Proof sketch.* Substituting z = 0 and y = 0, and then y = 1, forces αβ = βα = 1 for α = β⁻¹.
The identity then reduces to x ∧ (α²y ∨ ¬βz ∨ ¬β³y) = x, which holds for all y, z exactly when
β³ = α², that is, β⁵ = 1. ∎

**Observation 7.** On the ETP Zulip (thread "1485"), Tao asked whether every weak central groupoid
is either central or has a homomorphism onto T, and said he expected the answer to be no. The
32-element twisted model settles this for finite models. It is non-central and has **no**
homomorphism onto T, checked exhaustively in `search/wcg/twist.py`. So structure theory for finite
models cannot go through homomorphisms onto T.

## Computer checks

The models checked are the following.
- All models of size ≤ 8, up to the least-number heuristic, from `search/wcg/enum.c`; there are
  none of sizes 3, 5, 6 or 7.
- Random models of size 16 that have a homomorphism onto T (`enum3.c`, fibre option).
- The 32-element twisted model.

In every one of them, with k = min d and D = max d, the following hold:

| property | holds |
|---|---|
| Theorem 4 (in = out degree, uniform fibres) | yes (proved) |
| k·D = N, and the vertices of degree k number exactly k² | yes |
| every degree is k·2^j, and d(u)d(v)/N is a power of 2 on every edge | yes |
| every vertex has exactly k out- and k in-neighbours of degree D | yes |
| the rows {L_a⁻¹(v) : a ∈ I(v)} are closed under intersection, so every vertex has a tight out-edge and a tight in-edge | yes |
| x is determined by (O(x), I(x)) | yes |
| M has a homomorphism onto T | yes, except the twisted 32-element model |

Together these say N = 2^a·k², which is n² or 2n². The missing step is a proof that the "levels"
d(x)/k always form a Boolean pattern. In the twisted model they do so without any homomorphism
onto T.

## Files

- `search/wcg/enum.c` and `search/wcg/enum3.c`: model enumerators. `enum3.c` has an optional
  constraint forcing a homomorphism onto T.
- `search/wcg/*.py`: the structural checks above.
- `search/wcg/models8.txt` and `search/wcg/models16_sample.txt`: model tables, one row-major
  table per line, row a and column b holding a·b.
