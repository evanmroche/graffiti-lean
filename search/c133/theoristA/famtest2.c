#include "common.h"
static const Graph*GG; static int bestp; static int bestext; static int D[64][64];
static void ext2(int end,u64 inpath,u64 forb,int len){ if(len>bestp) bestp=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; ext2(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W; static long geocount;
static void geo(int cur,u64 path,u64 forb){ if(geocount>3000) return; if(cur==W){ geocount++; extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
static void analyze(const char*name, Graph*g, int doSa){
  GG=g; int n=g->n; int ecc[64]; int r=eccs(g,ecc); if(r<0){printf("%s disconnected\n",name);return;} if(hasC4(g)){printf("%s has C4\n",name);return;}
  for(int v=0;v<n;v++) distrow(g,v,D[v]);
  int P=pathnum(g); int k=P-r; int S=0; for(int v=0;v<n;v++) S+=lloc(g,v);
  int Ba=-1; if(doSa){ Ba=0; for(int z=0;z<n;z++){ bestp=0; ext2(z,1ULL<<z,0,1); Ba+=bestp-r; } }
  int Es=0; for(int w=0;w<n;w++){ W=w; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geocount=0; geo(z,1ULL<<z,0); if(bestext>Es) Es=bestext; } }
  printf("%-22s n=%2d r=%d P=%2d k=%2d S=%3d nk=%3d | S_a B=%3d %s | E*=%d n(1+E*)=%3d %s\n",name,n,r,P,k,S,n*k,Ba,(!doSa||S<=Ba)?"ok":"FAIL",Es,n*(1+Es),S<=n*(1+Es)?"ok":"FAIL"); fflush(stdout);
}
static Graph g;
static void gp(int N,int K){ memset(&g,0,sizeof g); g.n=2*N; for(int i=0;i<N;i++){ addE(&g,i,(i+1)%N); addE(&g,i,N+i); addE(&g,N+i,N+(i+K)%N);} }
// replace vertex c of degree 3 (nbrs a1,a2,a3) by 3 new vertices x,y,z: x~a1,a2 ; y~a2,a3 ; z~a3,a1. c is reused as x.
static void delta(int c){ int a[3],t=0; u64 nb=g.adj[c]; while(nb){a[t++]=ctz(nb); nb&=nb-1;} if(t!=3) return; for(int i=0;i<3;i++){ g.adj[c]&=~(1ULL<<a[i]); g.adj[a[i]]&=~(1ULL<<c);} int x=c,y=g.n++,z=g.n++; addE(&g,x,a[0]); addE(&g,x,a[1]); addE(&g,y,a[1]); addE(&g,y,a[2]); addE(&g,z,a[2]); addE(&g,z,a[0]); }
int main(){
  char nm[64];
  gp(5,2); analyze("Petersen",&g,1);
  gp(5,2); delta(0); analyze("Pet+delta(0)",&g,1);
  gp(5,2); delta(0); delta(7); analyze("Pet+delta(0,7)",&g,1);
  gp(5,2); delta(0); delta(2); analyze("Pet+delta(0,2)",&g,1);
  gp(5,2); delta(0); delta(2); delta(8); analyze("Pet+delta(0,2,8)",&g,1);
  gp(10,2); analyze("Dodecahedron",&g,0);
  gp(10,3); analyze("Desargues",&g,0);
  gp(8,3); analyze("Moebius-Kantor",&g,1);
  gp(7,2); analyze("GP(7,2)",&g,1);
  gp(7,2); delta(0); analyze("GP(7,2)+delta",&g,1);
  gp(6,2); analyze("GP(6,2)",&g,1);
  gp(9,2); analyze("GP(9,2)",&g,0);
  return 0;
}
