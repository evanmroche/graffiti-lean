// r=3,p<=6: does A2 + conj-for-components give L<=3n for some c? which c (centre / maxdeg)?
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
static long bound(const Graph*g,int c){ int n=g->n; u64 all=(n==64)?~0ULL:((1ULL<<n)-1); u64 A=g->adj[c], N2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; N2|=g->adj[a];} N2&=~A&~(1ULL<<c); u64 R=all&~A&~(1ULL<<c);
  int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g->adj[a]&A);} M/=2; int s=0; t=N2; while(t){int x=ctz(t); t&=t-1; u64 px=g->adj[x]&A; u64 q=g->adj[x]&N2; while(q){int y=ctz(q); q&=q-1; if(y>x && (g->adj[y]&A)==px) s++;}}
  long sum=2*popc(A)-M+2*popc(N2)-3*s; u64 rem=R; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g->adj[u];} nx&=R&~comp; comp|=nx; fr=nx;} rem&=~comp;
    if(popc(comp)>=2){ Graph h; int map[64]; induce(g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); sum+=(long)popc(comp)*(pk-rk);} } return sum; }
int main(){ char line[256]; long cnt=0, fany=0, fcent=0, fmax=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; cnt++;
    int okany=0, okc=0, okm=0; int md=0; for(int v=0;v<n;v++) if(I.deg[v]>md) md=I.deg[v];
    for(int c=0;c<n;c++){ long b=bound(&g,c); int ok= b<=3*n; if(ok){ okany=1; if(I.ecc[c]==3) okc=1; if(I.deg[c]==md) okm=1; } }
    if(!okany){ fany++; if(fany<=5) printf("no c: %s L=%ld n=%d\n",line,I.L,n);} if(!okc) fcent++; if(!okm) fmax++; }
  printf("r=3,p<=6 graphs %ld: fail(any c) %ld, fail(some centre) %ld, fail(some maxdeg) %ld\n",cnt,fany,fcent,fmax);
}
