from math import isqrt
N=3232819590; V=6644911
def params(a):
    m=N//a; r=isqrt(m); s=-(-(V-m)//a)
    bs=0
    for b in range(r+1):
        if b*(s-1-b)<m: bs=b
        else: break
    return m,r,s,bs
out=[]
for a in [1365,1430,1470]:
    m,r,s,bs=params(a)
    assert bs*(s-1-bs)<m and a*s+m>=V and 2*bs<=s-1
    out.append(f'''theorem case_{a} {{b c m : ℕ}} (hbc : b * c = m) (hN : {a} * m = 3232819590) (hab : {a} ≤ b)
    (hle : b ≤ c) : 6644911 ≤ {a} * b + b * c + {a} * c := by
  have hm : m = {m} := by omega
  subst hm
  have hb : b ≤ {r} := by nlinarith
  rcases Nat.lt_or_ge {bs} b with h | h
  · interval_cases b <;> omega
  · have hs : {s} ≤ b + c := by
      by_contra hlt
      push Not at hlt
      have : (b : ℤ) * c ≤ {bs} * ({s-1} - {bs}) := by
        have h3 : (c : ℤ) ≤ {s-1} - b := by omega
        have h4 : (b : ℤ) ≤ {bs} := by exact_mod_cast h
        nlinarith
      have : (b : ℤ) * c = {m} := by exact_mod_cast hbc
      omega
    nlinarith
''')
print("\n".join(out))
