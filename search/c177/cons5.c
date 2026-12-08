#include "common.h"
// S5 construction test. For each independent A (|A|>=2) and w in A with deg(w) < k := min_{A-w} deg.
static int compOf(const Graph*g,u64 S,int v,u64*out){ u64 seen=1ULL<<v,fr=seen; while(fr){u64 nx=0,t=fr; while(t){int u=ctz(t); t&=t-1; nx|=g->adj[u]&S;} nx&=~seen; seen|=nx; fr=nx;} *out=seen; return popc(seen); }
static int alphaS(const Graph*g,u64 S){ int best=0; for(u64 T=S;;T=(T-1)&S){ if(popc(T)>best && indep(g,T)) best=popc(T); if(!T)break;} return best; }
long fails=0, case2=0;
static void fail(const char*why,const char*line,u64 A,int w){ fails++; if(fails<15) printf("FAIL %s: %s A=%llx w=%d\n",why,line,(unsigned long long)A,w); }
static int bestComp(const Graph*g,u64 all,int a,u64*K){ u64 R=all&~(g->adj[a]|(1ULL<<a)); int best=0; *K=0; u64 t=R; while(t){int v=ctz(t); u64 C; compOf(g,R,v,&C); t&=~C; if(popc(C)>best){best=popc(C);*K=C;} } return best; }
int main(int argc,char**argv){ char line[256]; long cnt=0, tested=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  u64 all=(1ULL<<n)-1; int deg[64]; for(int v=0;v<n;v++) deg[v]=popc(g.adj[v]);
  for(u64 A=1;A<=all;A++){ if(!indep(&g,A) || popc(A)<2) continue;
   for(int w=0;w<n;w++){ if(!(A>>w&1)) continue; int k=99; for(int v=0;v<n;v++) if((A>>v&1)&&v!=w&&deg[v]<k) k=deg[v]; if(deg[w]>=k) continue; tested++;
   u64 B=all&~A;
   int bw; u64 Kw0; bw=bestComp(&g,all,w,&Kw0);
   int a0=-1,best=-1; u64 Kstar=0; for(int a=0;a<n;a++) if((A>>a&1)&&a!=w){ u64 K; int b=bestComp(&g,all,a,&K); if(b>best){best=b;a0=a;Kstar=K;} }
   int isCase2 = (bw>best); if(isCase2) case2++;
   u64 N0=g.adj[a0]; u64 attach=0; int ystar=-1; int bad=0;
   u64 W=0; if(Kstar){ u64 t=N0; while(t){int y=ctz(t);t&=t-1; if(g.adj[y]&Kstar) W|=1ULL<<y;} }
   u64 R=all&~(N0|(1ULL<<a0));
   // find w's component
   u64 Kw; compOf(&g,R,w,&Kw);
   int wtrouble = (Kw!=Kstar) && ((Kw&A)==(1ULL<<w));
   // choose ystar: prefer one adjacent to Kw if trouble
   if(Kstar){ u64 pref = wtrouble ? (W & ({u64 s=0; u64 t=N0; while(t){int y=ctz(t);t&=t-1; if(g.adj[y]&Kw) s|=1ULL<<y;} s;})) : 0; ystar = pref? ctz(pref) : ctz(W); attach|=1ULL<<ystar; }
   u64 rest=R&~Kstar; u64 zs=0;
   while(rest){ int v=ctz(rest); u64 K; compOf(&g,R,v,&K); rest&=~K;
     if(K==Kw && wtrouble) continue; // handle later
     if(K&A){ if(ystar<0){fail("no ystar",line,A,w); bad=1; break;} u64 t=K&A; while(t){int a=ctz(t);t&=t-1; if(!((g.adj[a]>>ystar)&1)){ fail("W not subset N(a')",line,A,w); bad=1;} } if(bad)break; }
     else { u64 t=N0; int yK=-1; u64 c=N0&attach; while(c){int y=ctz(c);c&=c-1; if(g.adj[y]&K){yK=y;break;}} if(yK<0){ while(t){int y=ctz(t);t&=t-1; if(g.adj[y]&K){yK=y;break;}} } attach|=1ULL<<yK; int r=ctz(g.adj[yK]&K); int z=r;
       if(popc(K)>=2){ int par[64]; for(int i=0;i<64;i++) par[i]=-2; par[r]=-1; int q[64],h=0,tl=0; q[tl++]=r; while(h<tl){int u=q[h++]; u64 nb=g.adj[u]&K; while(nb){int x=ctz(nb); nb&=nb-1; if(par[x]==-2){par[x]=u; q[tl++]=x;}}} z=q[tl-1]; }
       zs|=1ULL<<z; } }
   if(bad) continue;
   if(wtrouble){ // attach Kw at an existing attachment if possible, else new
     int yw=-1; u64 c=N0&attach; while(c){int y=ctz(c);c&=c-1; if(g.adj[y]&Kw){yw=y;break;}} if(yw<0){ u64 t=N0; while(t){int y=ctz(t);t&=t-1; if(g.adj[y]&Kw){yw=y;break;}} } attach|=1ULL<<yw; }
   u64 Xcand=(N0&~attach)|zs;
   if(popc(Xcand)<k-1){ if(!isCase2 && 0) {} fail(isCase2?"too few (case2)":"too few (maximizer not w)",line,A,w); continue; }
   u64 X=0; { u64 t=Xcand; int c=0; while(t && c<k-1){int x=ctz(t);t&=t-1; X|=1ULL<<x; c++;} }
   if(!conn(&g,all&~X)){ fail("G-X disconnected",line,A,w); continue; }
   if(!(g.adj[w]&B&~X)){ fail("w undominated",line,A,w); continue; }
   u64 Xp=0; { u64 t=X; while(t){int x=ctz(t);t&=t-1; if(!(g.adj[x]&B&~X)){ Xp|=1ULL<<x; if(!((g.adj[x]>>a0)&1)){ fail("X' not adj a0",line,A,w); bad=1; } } } }
   if(bad) continue;
   u64 D=B&~X; if(Xp) D|=1ULL<<a0;
   while(!conn(&g,D)){ int added=0; u64 t=A&~D; while(t){int a=ctz(t);t&=t-1; u64 nb=g.adj[a]&D; if(!nb) continue; u64 c1; compOf(&g,D,ctz(nb),&c1); if(nb&~c1){ D|=1ULL<<a; added=1; break; } } if(!added){ fail("cannot connect",line,A,w); bad=1; break; } }
   if(bad) continue;
   if(dom(&g,D)!=all){ fail("not dominating",line,A,w); continue; }
   if(popc(D)>popc(B)+alphaS(&g,B)-k){ fail("too big",line,A,w); continue; }
  } } }
 printf("graphs=%ld tested(A,w)=%ld case2=%ld fails=%ld\n",cnt,tested,case2,fails); }
