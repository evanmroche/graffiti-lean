#include "common.h"
// Strengthened recursion: SIH: sum l(H) <= |H| k(H) - 2 [H not tight], tight = {K2,K3,C5,C6,Petersen} (detected by sum l == n k)
// Goal for G: LHS' <= n k(G) - 2 [G not tight].
static void sub(const Graph*g,u64 S,Graph*h){ int idx[64],k=0; for(int v=0;v<g->n;v++) if(S>>v&1){ idx[v]=k; k++; } memset(h,0,sizeof *h); h->n=k; for(int v=0;v<g->n;v++) if(S>>v&1){ u64 t=g->adj[v]&S; while(t){int u=ctz(t);t&=t-1; h->adj[idx[v]]|=1ULL<<idx[u];} } }
static int sumL(const Graph*g){ int s=0; for(int v=0;v<g->n;v++) s+=lloc(g,v); return s; }
int main(int argc,char**argv){
  long cnt=0,badany=0; int maxdef=-100;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    int tightG = (sumL(&G)==n*k);
    long best=1L<<40;
    for(int c=0;c<n;c++) if(ecc[c]==r){
      u64 A=G.adj[c]; u64 all=(1ULL<<n)-1; u64 B=all&~A&~(1ULL<<c);
      u64 D2=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; D2|=G.adj[a];} D2&=B; }
      int muA=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; muA+=popc(G.adj[a]&A);} muA/=2; }
      int muC=0; { u64 t=D2; while(t){int y=ctz(t);t&=t-1; u64 q=G.adj[y]&D2; while(q){int z=ctz(q);q&=q-1; if(z>y && popc(G.adj[y]&G.adj[z]&A)) muC++;} } }
      long L=2*popc(A)+2*popc(D2)-muA-3*muC;
      u64 rem=B; while(rem){ int s=ctz(rem); u64 comp=1ULL<<s, fr=comp; while(fr){u64 nx=0; u64 f=fr; while(f){int v=ctz(f);f&=f-1; nx|=G.adj[v];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph H; sub(&G,comp,&H); int e2[64]; int rh=eccs(&H,e2); int ph=pathnum(&H); int kh=ph-rh; int th=(sumL(&H)==H.n*kh); L+= (long)H.n*kh - (th?0:2); } }
      long target = (long)n*k - (tightG?0:2);
      if(L-target<best) best=L-target;
    }
    cnt++; if(best>0){ badany++; if(badany<=6){ printf("FAIL excess=%ld k=%d P=%d r=%d tight=%d: ",best,k,P,r,tightG); printg(&G);} }
  ENDG
  printf("graphs=%ld fail=%ld\n",cnt,badany);
}
