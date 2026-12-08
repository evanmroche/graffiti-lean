import re,sys,glob
first={}
for f in sorted(glob.glob(sys.argv[1] if len(sys.argv)>1 else 'out_n*.txt')):
    n=int(re.search(r'n(\d+)',f).group(1))
    for line in open(f):
        m=re.match(r'(\S+)\s+app=\s*(\d+)\s+viol=\s*(\d+)\s+minslack=\s*(\S+)\s+ex=(\S*)',line)
        if not m: continue
        name,app,viol,ms,ex=m.groups()
        if int(viol)>0 and name not in first: first[name]=(n,int(viol),int(app),ex)
for k,v in sorted(first.items(), key=lambda x:x[1][0]): print(k,v)
