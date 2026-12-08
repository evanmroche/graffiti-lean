// Reduction inequality test: L(G) = 2|A| - |M| + 2|L2| - 3s + L(G[R]),  R = V \ N[c].
// RI(c): 2|A| - |M| + 2|L2| - 3s + sum_{K comp of G[R], |K|>=2} |K| (p(K)-r(K)) <= n (p - r)
#include "lib.h"
static int Lval(const Graph*g, u64 S){ int L=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; u64 N=g->adj[v]&S; int d=popc(N); int tr=0; u64 a=N; while(a){int u=ctz(a); a&=a-1; tr+=popc(g->adj[u]&N);} L+=d-tr/2;} return L; }
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){ char line[256]; long cnt=0, nofail=0, bad=0; int verbose=argc>1;
  double worst=1e9; char wl[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); cnt++;
    int p=I.p, r=I.rad; u64 all=(n==64)?~0ULL:((1ULL<<n)-1);
    int okany=0; double bestslack=-1e9;
    for(int c=0;c<n;c++){
      u64 A=g.adj[c], N2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; N2|=g.adj[a];} N2&=~A&~(1ULL<<c);
      u64 R=all&~A&~(1ULL<<c);
      int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g.adj[a]&A);} M/=2;
      int s=0; t=N2; while(t){int x=ctz(t); t&=t-1; u64 px=g.adj[x]&A; u64 q=g.adj[x]&N2; while(q){int y=ctz(q); q&=q-1; if(y>x && (g.adj[y]&A)==px) s++;}}
      // check identity
      int lhsid = 2*popc(A) - M + 2*popc(N2) - 3*s + Lval(&g,R);
      if(lhsid != I.L){ printf("IDENTITY FAIL %s c=%d %d vs %ld\n",line,c,lhsid,I.L); }
      long sum = 2*popc(A) - M + 2*popc(N2) - 3*s;
      u64 rem=R; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=R&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph h; int map[64]; induce(&g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); sum += (long)popc(comp)*(pk-rk); } }
      double slack = (double)n*(p-r) - sum; if(slack>bestslack) bestslack=slack; if(slack>=0) okany=1;
    }
    if(okany) nofail++; else { bad++; if(bad<=20) printf("NO c works: %s n=%d p=%d r=%d L=%ld best slack=%.0f\n",line,n,p,r,I.L,bestslack); }
    if(bestslack<worst){worst=bestslack; strcpy(wl,line);} 
  }
  printf("graphs=%ld ok=%ld bad=%ld worst best-slack=%.0f [%s]\n",cnt,nofail,bad,worst,wl);
}
