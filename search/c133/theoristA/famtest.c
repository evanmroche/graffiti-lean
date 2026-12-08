#include "common.h"
static const Graph*GG; static int bestp; static int bestext; static int D[64][64];
static void ext2(int end,u64 inpath,u64 forb,int len){ if(len>bestp) bestp=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; ext2(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W; static long geocount;
static void geo(int cur,u64 path,u64 forb){ if(geocount>5000) return; if(cur==W){ geocount++; extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
static void analyze(const char*name, Graph*g){
  GG=g; int n=g->n; int ecc[64]; int r=eccs(g,ecc); if(r<0){printf("%s disconnected\n",name);return;} if(hasC4(g)){printf("%s has C4\n",name);return;}
  for(int v=0;v<n;v++) distrow(g,v,D[v]);
  int P=pathnum(g); int k=P-r; int S=0; for(int v=0;v<n;v++) S+=lloc(g,v);
  int Ba=0; for(int z=0;z<n;z++){ bestp=0; ext2(z,1ULL<<z,0,1); Ba+=bestp-r; }
  int Es=0; for(int w=0;w<n;w++){ W=w; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geocount=0; geo(z,1ULL<<z,0); if(bestext>Es) Es=bestext; } }
  printf("%-22s n=%2d r=%d P=%2d k=%2d S=%3d nk=%3d slack=%3d | S_a B=%3d %s(%d) | E*=%d n(1+E*)=%3d %s\n",name,n,r,P,k,S,n*k,n*k-S,Ba,S<=Ba?"ok":"FAIL",Ba-S,Es,n*(1+Es),S<=n*(1+Es)?"ok":"FAIL");
}
static int nv; static Graph g;
static int newv(){ return nv++; }
static void pathbetween(int a,int b,int len){ int prev=a; for(int i=1;i<len;i++){ int x=newv(); addE(&g,prev,x); prev=x; } addE(&g,prev,b); }
int main(){
  char nm[64];
  for(int m=2;m<=12;m+=2){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(); for(int i=0;i<m;i++) pathbetween(a,b,3); g.n=nv; snprintf(nm,64,"theta3_%d",m); analyze(nm,&g); }
  for(int m=3;m<=10;m+=3){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(); for(int i=0;i<m;i++) pathbetween(a,b,3); for(int j=0;j<3;j++){int x=newv(); addE(&g,a,x); int y=newv(); addE(&g,b,y);} g.n=nv; snprintf(nm,64,"theta3_%d+3pend",m); analyze(nm,&g); }
  for(int m=2;m<=6;m+=2){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(),c=newv(); for(int i=0;i<m;i++){ pathbetween(a,b,3); pathbetween(b,c,3); pathbetween(c,a,3);} g.n=nv; snprintf(nm,64,"tritheta_%d",m); analyze(nm,&g); }
  for(int m=2;m<=6;m+=2){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(); for(int i=0;i<m;i++) pathbetween(a,b,4); g.n=nv; snprintf(nm,64,"theta4_%d",m); analyze(nm,&g); }
  for(int m=2;m<=6;m+=2){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(); for(int i=0;i<m;i++) pathbetween(a,b,5); g.n=nv; snprintf(nm,64,"theta5_%d",m); analyze(nm,&g); }
  // hub a with paths length 3 to hubs b1..bh, each pair (a,bi) joined by m paths
  for(int h=2;h<=3;h++) for(int m=2;m<=4;m+=2){ memset(&g,0,sizeof g); nv=0; int a=newv(); for(int j=0;j<h;j++){ int b=newv(); for(int i=0;i<m;i++) pathbetween(a,b,3);} g.n=nv; snprintf(nm,64,"startheta_h%d_m%d",h,m); analyze(nm,&g); }
  // Petersen with pendants
  { memset(&g,0,sizeof g); nv=10; for(int i=0;i<5;i++){addE(&g,i,(i+1)%5); addE(&g,i,i+5); addE(&g,5+i,5+(i+2)%5);} g.n=nv; analyze("Petersen",&g); for(int i=0;i<10;i++){int x=newv(); addE(&g,i,x);} g.n=nv; analyze("Petersen+pend",&g);}
  { memset(&g,0,sizeof g); nv=10; for(int i=0;i<5;i++){addE(&g,i,(i+1)%5); addE(&g,i,i+5); addE(&g,5+i,5+(i+2)%5);} int x=newv(); addE(&g,0,x); int y=newv(); addE(&g,x,y); g.n=nv; analyze("Petersen+tail2",&g);}
  // double broom a - path(len L) - b with p leaves each
  for(int L=1;L<=4;L++){ memset(&g,0,sizeof g); nv=0; int a=newv(),b=newv(); pathbetween(a,b,L); for(int i=0;i<6;i++){int x=newv(); addE(&g,a,x); int y=newv(); addE(&g,b,y);} g.n=nv; snprintf(nm,64,"dbroom_L%d",L); analyze(nm,&g); }
  // C5 blow: C5 with pendant triangles
  // Heawood
  { memset(&g,0,sizeof g); nv=14; for(int i=0;i<7;i++){ int L[3]={0,1,3}; for(int k=0;k<3;k++) addE(&g,i,7+((i+L[k])%7)); } g.n=nv; analyze("Heawood",&g); }
  // C6 corona, C5 corona
  for(int c=5;c<=8;c++){ memset(&g,0,sizeof g); nv=c; for(int i=0;i<c;i++) addE(&g,i,(i+1)%c); for(int i=0;i<c;i++){int x=newv(); addE(&g,i,x);} g.n=nv; snprintf(nm,64,"C%dcorona",c); analyze(nm,&g); }
  // theta3 with hub edges? theta3_m where hubs joined by an edge? creates C4? a-b edge + a-x-y-b path: a x y b a = C4. skip.
  // Petersen minus vertex, Petersen with subdivided edge
  return 0;
}
