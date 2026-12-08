// r=3, p<=6 graphs, centre c: components H of G - N[c]; compare L(H) with |H2| + 3|H3| + (#classes touched) 
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){ char line[256]; long cnt=0; long worstH=-100, worstG=-100; char wH[256]="", wG[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; cnt++;
    long bestG=1000;
    for(int c=0;c<n;c++){ if(I.ecc[c]!=3) continue; u64 all=(1ULL<<n)-1; u64 A=g.adj[c]; u64 L2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; L2|=g.adj[a];} L2&=~A&~(1ULL<<c); u64 R=all&~A&~(1ULL<<c);
      int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g.adj[a]&A);} M/=2;
      int s=0; t=L2; while(t){int x=ctz(t); t&=t-1; u64 px=g.adj[x]&A; u64 q=g.adj[x]&L2; while(q){int y=ctz(q); q&=q-1; if(y>x && (g.adj[y]&A)==px) s++;}}
      long tot=0, bud=popc(A)+3+M+3*s;
      u64 rem=R; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=R&~comp; comp|=nx; fr=nx;} rem&=~comp;
        Graph h; int map[64]; induce(&g,comp,&h,map); Info J; info(&h,&J,0); int h2=popc(comp&L2), h3=popc(comp&~L2); int ncl=0; t=A; while(t){int a=ctz(t); t&=t-1; if(g.adj[a]&comp) ncl++;}
        long ex = J.L - (h2 + 3*h3) ; tot += ex; long ex2 = ex - ncl; if(ex2>worstH){worstH=ex2; sprintf(wH,"%s c=%d |H|=%d h2=%d h3=%d L(H)=%ld ncl=%d",line,c,popc(comp),h2,h3,J.L,ncl);} }
      long slackG = bud - tot; if(slackG<bestG) bestG=slackG; }
    // note: we want existence of good c; record min over c? use max over c for 'some c'
  }
  printf("r=3 p<=6 graphs %ld ; worst (L(H) - h2 - 3h3 - #classes) = %ld [%s]\n",cnt,worstH,wH);
}
