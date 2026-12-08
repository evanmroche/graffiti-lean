from gen import crystals
cs=crystals(10**16)
bad=0
for c in cs:
    w,i,y=c['w'],c['i'],c['y']
    if (y*(y-1)-(i+1)*(i+2))%w: bad+=1
    j=w-2
    if (y-(i+1)*(i+2))%(j-2 if j!=2 else 10**30): bad+=1   # y = t_{i+1}(j) == t_{i+1}(2)=(i+1)(i+2) mod (j-2)
    # s_i = (L_{i+1}(j)-2)/(j-2): check a = 2 s_i - 1
    L=[2,j]
    for k in range(i+2): L.append(j*L[-1]-L[-2])
    if j!=2 and c['a']!=2*(L[i+1]-2)//(j-2)-1: bad+=1
print(len(cs),"crystals checked, failures",bad)
