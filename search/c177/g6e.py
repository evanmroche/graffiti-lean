import sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        for i in range(5,-1,-1): bits.append((v>>i)&1)
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
for s in sys.argv[1:]:
    n,E=dec(s); adj={v:[] for v in range(n)}
    for a,b in E: adj[a].append(b); adj[b].append(a)
    print(s,n,E); print({v:adj[v] for v in adj})
