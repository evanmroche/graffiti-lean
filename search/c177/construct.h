// Exact implementation of the construction in proof_177.md (Lemma 5 / Theorem 6).
// Input: connected graph g, independent set A (|A|>=2), w in A, k>=1 with deg(a)>=k for a in A\{w}.
// Output: connected dominating set D with |D| <= |B| + alpha(G[B]) - k  (checked by caller).
// Returns 0 on success, else an error code (assertion of the proof violated).
#include "common.h"
static u64 compOf(const Graph*g,u64 S,int v){ u64 seen=1ULL<<v,fr=seen; while(fr){u64 nx=0,t=fr; while(t){int u=ctz(t); t&=t-1; nx|=g->adj[u]&S;} nx&=~seen; seen|=nx; fr=nx;} return seen; }
static const char* ERR[]={"ok","k<1 or deg","W empty","W not subset N(a')","pureB no attachment","|Z|<k-1","G-X disconnected","x in X\\N0 has no nbr in B\\X","w undominated","a in A\\w undominated","cannot connect","D not dominating","D not connected","|Z|<deg(a0)-1","comp(G[D0])>c","connectors>comp-1","I not independent/size","X not subset B or Y not subset N0"};
static int construct(const Graph*g,u64 A,int w,int k,u64*Dout,u64*Xout,int*a0out){
  int n=g->n; u64 all=(n==64)?~0ULL:((1ULL<<n)-1); u64 B=all&~A;
  // Step 1: a0 in A\{w} maximizing |K(a)|, K(a)= component of G-N[a] containing w.
  int a0=-1,best=-1; u64 Ks=0;
  for(int a=0;a<n;a++) if((A>>a&1)&&a!=w){ if(popc(g->adj[a])<k) return 1; u64 R=all&~(g->adj[a]|(1ULL<<a)); u64 K=compOf(g,R,w); if(popc(K)>best){best=popc(K);a0=a;Ks=K;} }
  u64 N0=g->adj[a0]; u64 R=all&~(N0|(1ULL<<a0));
  // Step 2: W, y*
  u64 W=0; { u64 t=N0; while(t){int y=ctz(t);t&=t-1; if(g->adj[y]&Ks) W|=1ULL<<y;} } if(!W) return 2; int ys=ctz(W);
  u64 Y=1ULL<<ys, Zz=0;
  // Step 3: other components
  u64 rest=R&~Ks;
  while(rest){ int v=ctz(rest); u64 K=compOf(g,R,v); rest&=~K;
    if(K&A){ u64 t=K&A; while(t){int a=ctz(t);t&=t-1; if(!((g->adj[a]>>ys)&1)) return 3;} }
    else { u64 c=N0; int yK=-1; while(c){int y=ctz(c);c&=c-1; if(g->adj[y]&K){yK=y;break;}} if(yK<0) return 4; Y|=1ULL<<yK;
      int r=ctz(g->adj[yK]&K); // z = vertex of K at maximum distance from r in G[K]
      u64 seen=1ULL<<r, fr=seen, last=fr; while(fr){u64 nx=0,t=fr; while(t){int u=ctz(t);t&=t-1; nx|=g->adj[u]&K;} nx&=~seen; seen|=nx; if(nx) last=nx; fr=nx;}
      Zz|=1ULL<<ctz(last); } }
  u64 Z=(N0&~Y)|Zz; if(popc(Z)<k-1) return 5; if(popc(Z)<popc(N0)-1) return 13; if((Z&A)||(Y&~N0)) return 17;
  u64 X=0; { u64 t=Z; int c=0; while(t&&c<k-1){int x=ctz(t);t&=t-1; X|=1ULL<<x; c++;} }
  if(!conn(g,all&~X)) return 6;
  u64 Xp=0; { u64 t=X; while(t){int x=ctz(t);t&=t-1; if(!(g->adj[x]&B&~X)){ if(!((N0>>x)&1)) return 7; Xp|=1ULL<<x; } } }
  if(!(g->adj[w]&B&~X)) return 8;
  { u64 t=A&~(1ULL<<w); while(t){int a=ctz(t);t&=t-1; if(!(g->adj[a]&B&~X)) return 9;} }
  u64 D=B&~X; if(Xp) D|=1ULL<<a0;
  int c=ncomp(g,B&~X); int c0=ncomp(g,D); if(c0>c) return 14; u64 D0=D;
  { // explicit independent set: one rep per component of G[B\X], plus one vertex of X'
    u64 I=0, S=B&~X; while(S){ int v=ctz(S); u64 C=compOf(g,S,v); S&=~C; I|=1ULL<<v; } if(Xp) I|=1ULL<<ctz(Xp);
    if(!indep(g,I) || popc(I)!=c+(Xp?1:0) || (I&~B)) return 16; }
  while(!conn(g,D)){ int added=0; u64 t=A&~D; while(t){int a=ctz(t);t&=t-1; u64 nb=g->adj[a]&D; if(!nb) continue; u64 c1=compOf(g,D,ctz(nb)); if(nb&~c1){ D|=1ULL<<a; added=1; break; } } if(!added) return 10; }
  if(popc(D&~D0)>c0-1) return 15; if(D&X) return 6;
  if(dom(g,D)!=all) return 11;
  *Dout=D; *Xout=X; *a0out=a0; return 0; }
