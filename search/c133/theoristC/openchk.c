// r=2, p>=6, centre c: verify that every OPEN component H of G[B] (some longest induced path of H has a private endpoint) has p >= p_H + 2 and k(H) <= p-4.
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
static Graph *GG; static u64 Aset; static int target, found, *MAP; static Graph *HH;
static void dfs(int start, int end, u64 inpath, u64 forb, int len){ if(found) return;
  if(len==target){ int s=MAP[start], e=MAP[end]; int a=ctz(GG->adj[s]&Aset), b=ctz(GG->adj[e]&Aset); u64 pathG=0; u64 t=inpath; while(t){int v=ctz(t); t&=t-1; pathG|=1ULL<<MAP[v];}
    if(popc(GG->adj[a]&pathG)==1 || popc(GG->adj[b]&pathG)==1) found=1; return; }
  u64 cand=HH->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; dfs(start,v,inpath|(1ULL<<v), forb|(HH->adj[end]&~(1ULL<<v)), len+1); if(found) return;} }
int main(){ char line[256]; long nopen=0, bad=0, bad2=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=2||I.p<6) continue; int p=I.p;
    for(int c=0;c<n;c++){ if(I.ecc[c]!=2) continue; u64 all=(1ULL<<n)-1; u64 A=g.adj[c], B=all&~A&~(1ULL<<c);
      u64 rem=B; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)<2) continue; Graph h; int map[64]; induce(&g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h);
        GG=&g; Aset=A; target=pk; found=0; MAP=map; HH=&h; for(int s=0;s<h.n && !found;s++) dfs(s,s,1ULL<<s,0,1);
        if(found){ nopen++; if(pk-rk>p-4) bad++; if(p<pk+2) bad2++; } } } }
  printf("open components (r=2,p>=6): %ld ; with k(H)>p-4: %ld ; with p<p_H+2: %ld\n",nopen,bad,bad2);
}
