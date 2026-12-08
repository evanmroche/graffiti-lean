#include "construct.h"
// Random stress test of the construction on larger graphs (n up to 40).
static unsigned long long rs=88172645463325252ULL; static unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int main(int argc,char**argv){ long iters=atol(argv[1]); if(argc>2) rs^=atoll(argv[2]); long tested=0,fails=0,tight=0;
 for(long it=0;it<iters;it++){ Graph g; memset(&g,0,sizeof g); int n=6+rnd()%35; g.n=n; int mode=rnd()%4;
  // random spanning tree for connectivity
  for(int v=1;v<n;v++){ int u=rnd()%v; addE(&g,u,v); }
  int p = (mode==0)? 5 : (mode==1)? 15 : (mode==2)? 35 : 60; // percent density
  for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if((int)(rnd()%100)<p) addE(&g,u,v);
  if(mode==3){ // planted: dense B part + independent A part with high degrees
    int na=2+rnd()%(n/2); for(int a=0;a<na;a++){ g.adj[a]=0; } for(int u=0;u<n;u++) g.adj[u]&=~((1ULL<<na)-1);
    for(int a=0;a<na;a++){ int d=1+rnd()%(n-na); for(int j=0;j<d;j++){ int b=na+rnd()%(n-na); addE(&g,a,b);} }
    if(!conn(&g,(1ULL<<n)-1)) continue; }
  u64 all=(n==64)?~0ULL:((1ULL<<n)-1); int deg[64]; for(int v=0;v<n;v++) deg[v]=popc(g.adj[v]);
  for(int rep=0;rep<4;rep++){
   // random maximal independent set, then random subset of size>=2
   u64 A=0; int perm[64]; for(int i=0;i<n;i++) perm[i]=i; for(int i=n-1;i>0;i--){int j=rnd()%(i+1); int t=perm[i];perm[i]=perm[j];perm[j]=t;}
   for(int i=0;i<n;i++){ int v=perm[i]; if(!(g.adj[v]&A)) A|=1ULL<<v; }
   if(rep&1){ u64 A2=0; u64 t=A; while(t){int v=ctz(t);t&=t-1; if(rnd()%3) A2|=1ULL<<v;} A=A2; }
   if(popc(A)<2) continue; u64 B=all&~A; int aB=mis(&g,B);
   u64 t=A; while(t){ int w=ctz(t); t&=t-1; int k=99; for(int v=0;v<n;v++) if((A>>v&1)&&v!=w&&deg[v]<k) k=deg[v];
     tested++; u64 D,X; int a0; int e=construct(&g,A,w,k,&D,&X,&a0);
     if(e){ fails++; if(fails<10){ printf("FAIL[%s] n=%d\n",ERR[e],n);} continue; }
     if(popc(D)>popc(B)+aB-k){ fails++; if(fails<10) printf("FAIL size n=%d\n",n); }
     if(popc(D)==popc(B)+aB-k) tight++; } } }
 printf("tested=%ld fails=%ld tight=%ld\n",tested,fails,tight); }
