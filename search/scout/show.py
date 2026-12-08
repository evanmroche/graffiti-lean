import sys
def g6(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+= [(v>>(5-i))&1 for i in range(6)]
    E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
for s in sys.argv[1:]:
    n,E=g6(s); deg=[0]*n
    for a,b in E: deg[a]+=1; deg[b]+=1
    print(s,'n=',n,'m=',len(E),'E=',E,'deg=',deg)
