> Lead's summary of the reductions handed to the theorists. Paths refer to this repository: scripts are in `search/crystal/`.

# Crystal uniqueness: problem statement and the lead's reductions

## The conjecture

Source: M. Abrate, S. Barbero, U. Cerruti and N. Murru, "The biharmonic mean", Mathematical Reports
18(68) no. 4 (2016) 483-495, arXiv:1601.03081. It is in Google DeepMind's formal-conjectures as
`Arxiv.«1601.03081».crystals_components_unique` (FC100OpenSet1 benchmark).

An odd n is a **crystal** with components a, b if n = ab, a, b > 1, and (a+1)(b+1) | (a+b)^2. The
equivalent forms are (a+1)(b+1) | (ab+1)^2 and (a+1)(b+1) | (a+b)(ab+1); the Lean file proves
these. **Conjecture:** the unordered pair {a, b} is determined by n. The authors write "the proof (or a
counterexample) does not follow easily."

## Reductions found by the lead

Please re-verify each of these yourself; they are short. Write a = component <= b.

R1. **Families (Vieta).** Put w = (a+b)^2 / ((a+1)(b+1)), an integer. Then (a, b) = (c_i, c_{i+1}) are
consecutive terms of c_0 = 1, c_1 = 2w - 1, c_{i+1} = (w-2) c_i - c_{i-1} + w, with i >= 1. Here w >= 3,
and w = 3 gives only 35 = 5·7. Equivalently, with s_i = (c_i + 1)/2: s_0 = 1, s_1 = w,
s_{i+1} = (w-2)s_i - s_{i-1} + 2, and (s_i + s_{i+1} - 1)^2 = w s_i s_{i+1}. For w = 4, s_i = (i+1)^2.

R2. **(a+b) | (ab+1).** Write u := (ab+1)/(a+b). This is an integer for every crystal, because
sigma_i = s_i + s_{i+1} - 1 is divisible by w (sigma_i + sigma_{i-1} = w s_i and sigma_0 = w). Then
- ab + 1 = u(a+b) and a + b = w(u+1), so **n + 1 = m = w·u·(u+1)**;
- (a+1)(b+1) = w(u+1)^2.

R3. **Crystal criterion.** For 1 < a < b, n = ab is a crystal iff
**(a+b) | (ab+1) and (u+1) | (a+b), where u = (ab+1)/(a+b).**
The condition (a+b) | (ab+1) alone is NOT enough for uniqueness. Many n have two factorizations with
it, e.g. 2015 = 13·155 = 31·65, and 133055 = 65·2047 (a crystal) = 89·1495 (not a crystal). So the
second condition is essential.

R4. **(x, y) parametrization.** Put x := a - u and y := u + 1. Then x = (a^2-1)/(a+b), and:
- crystals <-> pairs of integers 2 <= x < y with **xy | x(x-2) + y(y-2)**;
- a = x + y - 1 and b = y - 1 + y(y-2)/x;
- w = (x+y)(x+y-2)/(xy) = j + 2, where x^2 + y^2 - jxy - 2x - 2y = 0;
- m = n + 1 = w y (y-1) = (x+y)(x+y-2)(y-1)/x.

Every solution descends by Vieta jumping, (x, y) -> (x(x-2)/y, x), to (0, 2). So the solutions with a
given j are exactly the consecutive pairs (t_i, t_{i+1}), i >= 1, of t_0 = 0, t_1 = 2,
t_{i+1} = j t_i - t_{i-1} + 2. All t_i are even, and t_{i-1} t_{i+1} = t_i(t_i - 2).

R5. **Equivalent forms.**
- (u+1) | x(x-2). This is y | x(x-2).
- If x >= 3 then y <= x(x-2), so there are finitely many y for each x. x = 2 gives the family
  y = 2w - 2 (i = 1), a = 2w-1, b = 2(w-1)^2 - 1, m = 2w(w-1)(2w-3).
- With r := x(x-2)/y, the condition is x | (y + r - 2), and then j = (y + r - 2)/x.

R6. **Size facts.**
- u < a < 2u.
- b < a^2, because (a+b) | (a^2 - 1); so n^{1/3} < a < n^{1/2}.
- 3 <= w <= u.
- (b-a)^2 = (a+b)^2 - 4n = w(w-4)(u+1)^2 + 4w(u+1) + 4.
- Equivalently (a-u)(b-u) = u^2 - 1 with (u+1) | (a - u)(a - u - 2).

R7. **Two crystals for the same n.** Suppose n = ab = cd with a < c <= d < b. Then:
- u = m/(a+b) < u' = m/(c+d), and w > w';
- m = w u(u+1) = w' u'(u'+1);
- with a = g·alpha, c = g·gamma, b = gamma·h, d = alpha·h and gcd(alpha, gamma) = 1:
  P = a+b and Q = c+d both divide m = g·alpha·gamma·h + 1;
- G = gcd(P, Q) divides gamma^2 - alpha^2, and G >= PQ/m.

## Computation so far (scout, independent code)

No n has two crystal decompositions among:
- all a <= 2·10^6 (complete for n <= 4·10^12);
- all 29,670,120 crystals <= 10^23, enumerated through the recurrences.
