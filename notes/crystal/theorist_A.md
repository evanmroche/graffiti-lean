# Crystal uniqueness: theorist A report (divisibility and size)

Author: theorist A. Date: 2026-12-08.

## 0. Verdict

**No proof and no counterexample.** I could not prove the conjecture. I also argue (Section 6) that the
divisibility and size approach cannot prove it by itself, because the conjecture contains a separated-variables
equation with no local obstruction, and that equation needs a genuinely global method.

What this report proves, with complete elementary arguments that should formalize well:

1. **Structure theorem (Thm 2.2, Cor 2.3).** A crystal is the same thing as a solution of
   X^2 - wXY + wY^2 = 1 with X >= 2 and Y >= 1. The crystal is then {2X^2 - 1, 2wY^2 - 1}. Equivalently, it is
   a pair of positive integers (Y, Z) with Y | Z^2 - 1 and Z | Y^2 - 1. In that case
   n + 1 = 2wN(2N - 1), a + b = 2wN and (a+1)(b+1) = 4wN^2, where N = XY = (u+1)/2.
   The pair (w, N) determines the crystal.
2. **Index structure and monotonicity (Thm 3.1).** The crystals with a given w form one chain, indexed by
   i >= 1. N_i(w) is an explicit integer polynomial of degree i in w, and m(w,i) = 2wN_i(2N_i - 1) is strictly
   increasing in w and in i.
3. **Collision structure (Thm 4.1).** Suppose n has two different crystal decompositions, named so that
   a < c. Then N < N', w > W, i < I, I >= 2 and W >= 4. Also w <= N + 1, with equality exactly when i = 1, and
   N' < (N+1)^{3/2}/sqrt(2). Section 4 lists further gcd constraints.
4. **Reduction to one equation per index pair (Cor 4.2).** The conjecture holds if and only if, for all
   1 <= i < I and all integers w > W >= 4,
   w N_i(w)(2N_i(w) - 1) != W N_I(W)(2N_I(W) - 1).
   The simplest case, (i, I) = (1, 2), is the equation
   **w(w-1)(2w-3) = W(W-1)(W-2)(2W^2 - 6W + 3).**
5. **Negative results (Section 6), proved.** Congruences cannot do the job. For every index pair and every
   modulus M, (w, W) = (0, 0) mod M solves the equation, so no local obstruction exists. A square condition
   modulo any divisor of m holds automatically. And u is not determined by divisibility alone.
6. **An elementary sub-case (Prop 5.1).** The pair (i, I) = (1, 4) never collides. The proof uses Runge's
   method: a polynomial sandwich, then a finite check of 531 values. The same method should handle every pair
   with gcd(2i+1, 2I+1) > 1. It cannot handle coprime pairs such as (1,2), (1,3) and (2,3), where the curve has
   a single place at infinity.

The lead's reductions R1–R7, and the halved form and divisibility chain from the coordinator's message, all
follow from Section 2. Section 7 gives the dictionary.

Notation: a crystal is a pair of odd integers 1 < a < b with (a+1)(b+1) | (a+b)^2. Write n = ab and
m = n + 1, P = a + b, w = P^2/((a+1)(b+1)) and u = (ab+1)/(a+b). For a second decomposition n = cd with
a < c <= d < b, write Q = c + d, and use W, U, N', I for the parameters of (c, d).

---

## 1. Basic lemma

**Lemma 1.1** (pure algebra). For odd a, b >= 3 put s = (a+1)/2 and t = (b+1)/2. Then a + b = 2(s+t-1) and
(a+1)(b+1) = 4st. So (a+1)(b+1) | (a+b)^2 if and only if st | (s+t-1)^2, and the two quotients are equal:
w = (s+t-1)^2/(st).

**Lemma 1.2** (divisibility). If st | (s+t-1)^2, then gcd(s, t) = 1.
*Proof.* Let d divide s and t. Then d | st, so d | (s+t-1)^2. Also s + t = 0 (mod d), so
(s+t-1)^2 = 1 (mod d). Hence d | 1. ∎

## 2. Structure theorem

**Theorem 2.1** (Vieta descent; divisibility and size). Let w >= 1 and let s, t >= 1 be integers with
(s+t-1)^2 = wst. Then there are integers X, Y >= 0 with

    X^2 + wY^2 - 1 = wXY      and      {s, t} = {X^2, wY^2}.

Conversely, any X, Y >= 0 with X^2 + wY^2 - 1 = wXY give a solution (s, t) = (X^2, wY^2).

*Proof.* The converse is algebra: (X^2 + wY^2 - 1)^2 = w^2X^2Y^2 = w·X^2·(wY^2).

For the main claim, use strong induction on s + t. The claim is symmetric in s and t, so assume s <= t.
Expanding gives

    (s + T - 1)^2 - wsT = T^2 - (ws - 2s + 2)T + (s-1)^2 =: phi(T),

so phi(t) = 0. Put t' := (ws - 2s + 2) - t, an integer. By Vieta, phi(t') = 0 and t·t' = (s-1)^2. So
(s + t' - 1)^2 = w s t', and t' >= 0 because t > 0.

* **Case t' = 0.** Then s = 1, and t^2 = wt gives t = w. Take X = Y = 1. Then 1 + w - 1 = w = wXY. ✓
* **Case t' >= 1.** Here t' = (s-1)^2/t <= (s-1)^2/s < s <= t, so (t', s) is a solution with smaller sum. By
  induction, {t', s} = {X0^2, wY0^2} with X0^2 + wY0^2 - 1 = wX0Y0 and X0, Y0 >= 0. Rearranged, this identity
  reads both as X0^2 - 1 = wY0(X0 - Y0) and as wY0^2 - 1 = X0(wY0 - X0).
  * **If s = X0^2 and t' = wY0^2:** then Y0 >= 1, because t' >= 1. So
    t = (s-1)^2/t' = w^2Y0^2(X0-Y0)^2/(wY0^2) = w(X0 - Y0)^2.
    Put X = X0 and Y = X0 - Y0. Then Y >= 0, because wY0(X0 - Y0) = X0^2 - 1 >= 0. Also
    X^2 + wY^2 - 1 - wXY = X0^2 - 1 - wY0(X0 - Y0) = 0. ✓
  * **If s = wY0^2 and t' = X0^2:** then X0 >= 1 and t = (wY0^2 - 1)^2/X0^2 = (wY0 - X0)^2.
    Put X = wY0 - X0 and Y = Y0. Then X >= 0, because X0·X = wY0^2 - 1 >= 0. Also
    X^2 + wY^2 - 1 - wXY = X(X - wY0) + wY0^2 - 1 = -X0·X + wY0^2 - 1 = 0. ✓ ∎

(Lean: induction on s + t. The only non-ring steps are t·t' = (s-1)^2 and t' < s.)

**Corollary 2.2** (crystal parametrization). Odd integers 1 < a < b form a crystal if and only if there are
integers w, X, Y with X >= 2, Y >= 1, X^2 - wXY + wY^2 = 1 and {a, b} = {2X^2 - 1, 2wY^2 - 1}. Then w >= 3, and,
writing N := XY:

* (i) w = (a+b)^2/((a+1)(b+1));
* (ii) a + b = 2wN;
* (iii) (a+1)(b+1) = 4wN^2, so 2(a+b) | (a+1)(b+1) | (a+b)^2, with quotients N and w;
* (iv) u = (ab+1)/(a+b) = 2N - 1, that is, N = (u+1)/2;
* (v) **m = n + 1 = 2wN(2N - 1)**;
* (vi) gcd(X, Y) = gcd(X, w) = 1;
* (vii) Y < X. With Z := X - Y >= 1: Y^2 + Z^2 - (w-2)YZ = 1, gcd(Y, Z) = 1, Y | Z^2 - 1 and Z | Y^2 - 1;
* (viii) gcd(a, b) = 1.

*Proof.* (=>) Lemma 1.1 gives st | (s+t-1)^2 with quotient w. Theorem 2.1 then gives X, Y. Y >= 1 because
wY^2 is one of s, t, and both are >= 2. X >= 2 because X^2 is one of s, t.
(<=) By the converse of Theorem 2.1, s = X^2 and t = wY^2 satisfy (s+t-1)^2 = wst. So 2s - 1 and 2t - 1 are odd
and > 1, and (2s)(2t) | (2(s+t-1))^2. They are distinct: if s = t then s^2 | (2s-1)^2, which forces s = 1,
contradicting X >= 2.

The remaining items are algebra, except where noted.
* (ii) a + b = 2(X^2 + wY^2 - 1) = 2wXY.
* (iii) (a+1)(b+1) = 4X^2·wY^2.
* (v) n = (2X^2-1)(2wY^2-1) = 4wN^2 - 2(X^2 + wY^2) + 1 = 4wN^2 - 2wN - 1.
* (iv) Follows from (ii) and (v).
* (vi) A common divisor of X and Y, or of X and w, divides 1 by the equation.
* (vii) X^2 - 1 = wY(X - Y) > 0 gives X > Y. Expanding gives Y^2 + (X-Y)^2 - (w-2)Y(X-Y) = X^2 - wXY + wY^2 = 1,
  so YZ | Y^2 + Z^2 - 1, and the rest follows.
* w >= 3: Y(X - Y) <= X^2/4, so w = (X^2 - 1)/(Y(X-Y)) >= 4 - 4/X^2 >= 3.
* (viii) By (ii) and (v), a + b divides m = ab + 1. A common divisor of a and b divides a + b and ab, so it
  divides 1. ∎

**Corollary 2.3** (the (Y, Z) form). The crystals are exactly the images of the ordered pairs (Y, Z) of
positive integers with Y | Z^2 - 1 and Z | Y^2 - 1. Such Y and Z are automatically coprime. The image is

    X = Y + Z,   w = (X^2 - 1)/(YZ) = (Y^2 + Z^2 - 1)/(YZ) + 2,   crystal {2X^2 - 1, 2wY^2 - 1},
    n + 1 = 2wY(Y+Z)(2Y(Y+Z) - 1).

*Proof.* Coprime Y and Z satisfy YZ | Y^2 + Z^2 - 1 if and only if Y | Z^2 - 1 and Z | Y^2 - 1. Also
X^2 - 1 = Y^2 + Z^2 - 1 + 2YZ. Now apply Cor 2.2. ∎

(Swapping Y and Z gives the other neighbour of 2X^2 - 1 in the same w-chain.)

**Lemma 2.4** ((w, N) determines the crystal). If two crystal decompositions of the same n have the same N, or
the same w, or the same u, then they are equal.
*Proof.* m = 2wN(2N-1) is fixed. The same N gives the same w; the same u gives the same N. If w is the same,
then 2wN(2N-1) is strictly increasing in N, so N is the same. So a + b = 2wN and ab = n are the same, and the
pairs agree. ∎

**Lemma 2.5** (size; divisibility and size). w <= N + 1, with equality if and only if Y = 1. If Y >= 2, then
w <= N - 1. Equivalently u >= 2w - 3, which sharpens R6's w <= u.
*Proof.* Put k = w - 2 = (Y^2 + Z^2 - 1)/(YZ).
* If Y = 1, then k = Z, so N = 1 + Z = w - 1.
* If Y >= 2, then k < Y/Z + Z/Y <= Y + Z, and N - (Y + Z + 2) = (Y-1)(Y+Z) - 2 >= Y + Z - 2 >= 1. So w <= N - 1. ∎

Checks: check_param.py compares all crystals with n <= 2·10^6 (120 crystals, by brute force) against Cor 2.2,
Cor 2.3 and Lemma 2.5. Every item holds, and the (Y, Z) enumeration gives exactly the same 120 crystals.

## 3. Chains, indices, monotonicity

For k >= 1 let V_0 = 0, V_1 = 1 and V_{l+1} = kV_l - V_{l-1}.

**Theorem 3.1.**
* (a) For k >= 2, the positive solutions of Y^2 + Z^2 - kYZ = 1 are exactly (V_l, V_{l+1}) and (V_{l+1}, V_l)
  for l >= 1. For k = 1 the only one is (1, 1).
* (b) Let w = k + 2. Give the crystal of (V_l, V_{l+1}) index i = 2l - 1, and the crystal of (V_{l+1}, V_l)
  index i = 2l. The w = 3 crystal (1,1) gets i = 1. Then N_{2l-1} = V_l(V_l + V_{l+1}) and
  N_{2l} = V_{l+1}(V_l + V_{l+1}). Explicitly:
  * N_1 = w - 1,
  * N_2 = (w-1)(w-2),
  * N_3 = (w-2)(w^2 - 3w + 1),
  * N_4 = (w-1)(w-3)(w^2 - 3w + 1).

  This i is the lead's i: N_i = t_{i+1}/2.
* (c) For w >= 4, N_i(w) is strictly increasing in i. For each fixed i, it is strictly increasing in w
  (including w = 3 -> 4 when i = 1).
* (d) m(w, i) = 2wN_i(2N_i - 1) is strictly increasing in w and in i.

*Proof.*
(a) Classical Vieta jumping. Y = Z forces k = 1 and Y = 1. Take Y > Z >= 1. The quadratic
T^2 - kZT + Z^2 - 1 has roots Y and Y' = kZ - Y = (Z^2 - 1)/Y, and 0 <= Y' < Z. So (Z, Y') is a solution with a
smaller maximum. If Y' = 0, then Z = 1 and Y = k, which is (V_2, V_1). Otherwise, by induction,
(Z, Y') = (V_l, V_{l-1}), so Y = kV_l - V_{l-1} = V_{l+1}. The case Y < Z is symmetric. Conversely,
V_{l+1}^2 + V_l^2 - kV_lV_{l+1} is invariant under the step. For k >= 2, V is strictly increasing:
V_{l+1} - V_l >= V_l - V_{l-1} >= ... >= 1.
(b) Substitution into Cor 2.3.
(c) In i: N_{2l-1} < N_{2l} < N_{2l+1}, because V is strictly increasing.
In w: let delta_l = V_l(k+1) - V_l(k). Then delta_0 = delta_1 = 0 and
delta_{l+1} - delta_l = (k-1)delta_l - delta_{l-1} + V_l(k+1). By induction, for k >= 2, delta_{l+1} - delta_l
>= V_l(k+1) > 0 for l >= 1, so delta_l > 0 for l >= 2. Each N_i contains some V_l with l >= 2.
(d) Follows from (c). ∎

Check: check_cong.py verifies, on all 144,251 crystals with m <= 10^16, the formula
a = 2(L_{i+1}(j) - 2)/(j - 2) - 1 with Lucas L and j = w - 2 (equivalently s_i = U_{i+1}(sqrt w)^2), and the
congruences below.

**Remark 3.2** (congruences, proved by reducing the recurrence; not needed later). With y = 2N:
* y(y-1) = (i+1)(i+2) (mod w);
* y = (i+1)(i+2) (mod w - 4);
* y = 0 or 2 (mod w - 2) and (mod w - 1).

So m = w(i+1)(i+2) (mod w^2). For w > (i+1)(i+2), the residue of m/w mod w is the pronic number (i+1)(i+2).

## 4. Structure of a hypothetical collision

**Theorem 4.1.** Let n = ab = cd be two different crystal decompositions with a < c <= d < b and parameters
(w, i, N), (W, I, N'). Then:

* (1) a + b > c + d, N < N', u < U, w > W;
* (2) i < I, I >= 2, W >= 4;
* (3) w <= N + 1, with equality if and only if i = 1, and N' < (N+1)^{3/2}/sqrt(2);
* (4) R7 holds: gcd(a,b) = gcd(c,d) = 1. Hence a = g·alpha, c = g·gamma, b = gamma·h, d = alpha·h with g,
  alpha, gamma, h pairwise coprime, alpha < gamma. P and Q divide m, and G = gcd(P, Q) divides gamma^2 - alpha^2;
* (5) skeleton: with G = gcd(P,Q), P = Gp and Q = Gq: m = kGpq for an integer k, u = kq, U = kp,
  (kq+1) | Gp and (kp+1) | Gq;
* (6) gcd(2N(2N-1), 2N'(2N'-1)) >= 2N'(2N'-1)/(N+1). The coordinator's bound with y = 2N, sharpened by
  Lemma 2.5;
* (7) G1 := gcd((a+1)(b+1), (c+1)(d+1)) divides P - Q, and G1 >= (u+1)(U+1)/(u+U+1) > (u+1)/2.

*Proof.*
(1) (a+b)^2 - (c+d)^2 = (b-a)^2 - (d-c)^2 > 0. Then 2N - 1 = m/(a+b) < m/(c+d) = 2N' - 1, and
w = m/(2N(2N-1)) > W.

(2) If i >= I, then m = m(w,i) >= m(w,I) > m(W,I) = m by Thm 3.1(d). Since i < I, we get I >= 2, and w = 3
has only i = 1, so W >= 4.

(3) Lemma 2.5 with W >= 4 gives 8N'(2N'-1) <= m <= 2(N+1)N(2N-1). So 4N'^2 <= 8N'^2 - 4N' < 2(N+1)^3.

(4) gcd(a, b) = gcd(c, d) = 1 is Cor 2.2(viii). In the four-number form (g = gcd(a,c), so gcd(alpha, gamma) = 1):
* gcd(g, gamma), gcd(g, h) and gcd(alpha, h) each divide gcd(a, b) = 1 (the first factor divides a, the second b);
* gcd(g, alpha) and gcd(gamma, h) each divide gcd(c, d) = 1.

P | m because m = (a+b)(2N-1). Also gamma·P - alpha·Q = h(gamma^2 - alpha^2) and
alpha·P - gamma·Q = g(alpha^2 - gamma^2). gcd(P, g) | gcd(a+b, a) = 1, and likewise gcd(P, h) = 1.

(5) lcm(P, Q) | m. Write m = k·lcm(P,Q) = kPQ/G. Then u = m/P = kq, and u + 1 | P (Cor 2.2(ii) and (iv)).

(6) lcm(y(y-1), y'(y'-1)) | m = w·y(y-1) <= (N+1)y(y-1).

(7) (a+1)(b+1) - (c+1)(d+1) = P - Q. Also (a+1)(b+1) = w(u+1)^2 and (c+1)(d+1) = W(U+1)^2 both divide m^2, so
k1 := m^2 G1/((a+1)(b+1)(c+1)(d+1)) = G1·uU/((u+1)(U+1)) is a positive integer. So G1 - k1 =
G1(u+U+1)/((u+1)(U+1)) is a positive integer. ∎

**Corollary 4.2** (reduction to one equation per index pair). The conjecture is equivalent to: for all
1 <= i < I and all integers w > W >= 4,

    w N_i(w) (2N_i(w) - 1) != W N_I(W) (2N_I(W) - 1).

By Lemma 2.4 and Thm 4.1, a collision gives a solution of one of these equations. Conversely, a solution
gives two crystals with the same m, and they differ because w != W. Since deg N_i = i, the
(i, I) equation is a separated-variables equation F(w) = G(W) of degrees (2i+1, 2I+1), with equal leading
coefficients 4. The (1, 2) case is

    w(w-1)(2w-3) = W(W-1)(W-2)(2W^2 - 6W + 3).

## 5. An index pair settled elementarily (Runge's method)

**Proposition 5.1.** The i = 1 and I = 4 families never collide: 2w(w-1)(2w-3) != m(W, 4) for all W >= 4 and
w >= 3.

*Proof* (exact rational arithmetic in runge14.py). Put f(w) = 2w(w-1)(2w-3), g(W) = 2WN_4(2N_4 - 1) with
N_4 = (W-1)(W-3)(W^2-3W+1), and

    h(W) = W^3 - (14/3)W^2 + (47/9)W + 19/162.

h is chosen so that E := g - f(h) has degree 5. Then:
* E has leading coefficient 146/81;
* F2 := f(h + 1/162) - g has degree 6, with leading coefficient 2/27;
* by the Cauchy bound, both E and F2 are positive for W >= 534;
* f is increasing on [2, oo), and h(W) >= 2 there.

So f(h) < f(w) < f(h + 1/162), which gives 162h(W) < 162w < 162h(W) + 1. But
162h(W) = 162W^3 - 756W^2 + 846W + 19 is an integer, a contradiction. For 4 <= W <= 534, a direct check finds
no integer w with f(w) = g(W). ∎

The same sandwich should work for every pair with (2i+1) | (2I+1), because the curve then has a rational
branch at infinity. More generally, Runge's method applies whenever gcd(2i+1, 2I+1) > 1. It is elementary for
each pair, but I have no uniform version. It **does not** apply to coprime pairs, for example (1,2), (1,3),
(2,3) and (1,5), where there is a single place at infinity.

## 6. Why divisibility and size alone cannot finish (proved negative results)

**6.1. Square conditions modulo divisors of m say nothing** (algebra). For P = a + b with ab = n and any
e | m, we have P^2 - 4m + 4 = (b-a)^2 (mod e) identically, because 4n = 4m - 4. So "P^2 - 4n is a square mod e"
holds for every factorization. More generally, every reduction of the crystal conditions modulo a divisor of
m collapses to ab = -1.

**6.2. No local obstruction for any index pair** (algebra). w | m(w, i) for every i. So for every modulus M,
w = W = 0 (mod M) solves m(w,i) = m(W,I) mod M, and both sides tend to +oo. Each equation in Cor 4.2 has
solutions mod every M and real solutions, so congruences cannot rule it out. The data agree:
* localobs.py found no modulus M < 400 separating (i, I) for i < I <= 5;
* classobs.py found no separating pair of index classes mod Pi for M in {5, 7, 8, 9, 16, 25, 27}.

**6.3. The (1,2) case.** Its equation has bidegree (3,5) with coprime degrees. That means a single place at
infinity, and genus 4 if the curve is smooth. I checked smoothness heuristically, not rigorously. Integral
points on such curves are normally handled with Baker's method or Chabauty, not with elementary means. Since
the conjecture implies that this equation has no solutions with w > W >= 4, an elementary proof of the
conjecture would also give an elementary solution of this equation, and of infinitely many similar ones.

**6.4. u is not characterized by divisibility** (data). Among the 15,229 crystals with m <= 10^13, 113 have
some t > u with t(t+1) | m and 3 <= m/(t(t+1)) <= (t+3)/2. The first is m = 11340 (w = 15, u = 27, t = 35).
So any intrinsic characterization of u must use the square condition.

**6.5. One-sided strengthenings are false, with an asymmetry I cannot explain** (data, weakpairs.c,
a < 2·10^5, odd n only). Call (a,b) weak if (a+b) | (ab+1). There are 1197 pairs of distinct weak
decompositions of the same odd n:

| Class | Count |
|-------|-------|
| both weak only | 1178 |
| smaller-a pair a crystal, larger-a pair only weak | 19 (first: 133055 = 65·2047 = 89·1495) |
| larger-a pair a crystal, smaller-a pair only weak | **0** |
| both crystals | 0 |

So the statement "a crystal (c, d) has no weak decomposition with a < c" (★) is consistent with the data, and
it would imply the conjecture. I think the asymmetry is distributional: the outer decompositions in weak
collisions tend to be near-square, like (2t-1)(2t+1). I did not find a proof of (★).

## 7. Dictionary with the lead's notation

| Lead | This report |
|------|-------------|
| y = u + 1 | 2N |
| x | t_i = 2N_{i-1} |
| z | t_{i+2} = 2N_{i+1} |
| R4 identity t_{i-1}t_{i+1} = t_i(t_i - 2) | N_{i-1}N_{i+1} = N_i(N_i - 1) |
| halved form (X_h, Y_h, Z_h) | (N_{i-1}, N_i, N_{i+1}) |
| s_i = (c_i + 1)/2 | {X^2, wY^2} (alternately the square and the w-times-square term of the chain); s_i = U_{i+1}(sqrt w)^2 |
| R2: n + 1 = wu(u+1) | Cor 2.2(v) |
| R3 criterion | Cor 2.2 |
| R6: u < a < 2u, b < a^2, 3 <= w <= u | b < a^2/2 from t | (s-1)^2; w <= (u+3)/2 from Lemma 2.5 |

## 8. Most promising unexplored ideas

1. **Runge for gcd(2i+1, 2I+1) > 1, made uniform.** Settle all such pairs at once by using N_i = (Chebyshev
   product) to write the Puiseux branch explicitly. This removes infinitely many pairs elementarily, but not
   the coprime ones.
2. **The (1,2) curve.** Look for a map to an elliptic curve of rank 0, or try a Skolem or Chabauty argument. If
   (1,2) yields to some trick, the trick may generalize through the Chebyshev structure:
   m(w, i) = 2(l_{2i+3}(s) - s)(2l_{2i+3}(s) - s^3 + 2s)/(s^2-4)^2, where s = sqrt(w) and l_k is the
   Lucas–Dickson polynomial.
3. **Approximation identity.** A collision forces
   N·sqrt(w) - N'·sqrt(W) = (sqrt(w) - sqrt(W))/4 + O(w^{3/2}/N),
   with N·sqrt(w) = w·eps_w·Y^2 + 1/sqrt(w-4) + o(1) and eps_w = (sqrt(w) + sqrt(w-4))/2. This is a linear form
   in two quadratic units, the natural setting for Baker's method. It is the most likely route to finiteness,
   though not an elementary one.
4. **Prove (★), the one-sided strengthening of Section 6.5.**

## 9. Computations

All scripts are in `search/crystal/theoristA/`: check_param.py, check_cong.py, runge14.py, localobs*.py, classobs.py,
pronic.py, weakpairs.c, analyze*.py, gen.py.

**Note on verify_ext.c.** The w = 4 family grows only polynomially, roughly (LIM/4)^{1/4} members, so storing
all members is infeasible at large limits; the program refuses exponents above 26. Its completed runs found no
collision for m <= 10^30. The lead's famcheck3.c (search/crystal/) tests the w = 4 family by formula and covers 10^36.
