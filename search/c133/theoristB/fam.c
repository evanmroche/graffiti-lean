#include "lib.h"
static void rep(const char*nm, Graph*g){ Info I; info(g,&I,1); printf("%-28s n=%2d m=%3d T=%d rad=%d diam=%d p=%2d lavg=%.3f  p-r-lavg=%.3f  C4=%d\n",nm,g->n,I.m,I.T,I.rad,I.diam,I.p,(double)I.L/g->n,I.p-I.rad-(double)I.L/g->n,hasC4(g)); fflush(stdout);}
int main(){ Graph g; char nm[64];
  // incidence graphs of PG(2,q), q=2,3 (n=14,26)
  int qs[2]={2,3};
  for(int qi=0;qi<2;qi++){ int q=qs[qi]; int pts[64][3],np=0;
    for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int c=0;c<q;c++){int v[3]={a,b,c},f=-1;for(int k=0;k<3;k++)if(v[k]){f=k;break;} if(f<0||v[f]!=1)continue; pts[np][0]=a;pts[np][1]=b;pts[np][2]=c;np++;}
    memset(&g,0,sizeof g); g.n=2*np; for(int i=0;i<np;i++)for(int j=0;j<np;j++) if((pts[i][0]*pts[j][0]+pts[i][1]*pts[j][1]+pts[i][2]*pts[j][2])%q==0) addE(&g,i,np+j);
    sprintf(nm,"Inc PG(2,%d)",q); rep(nm,&g); }
  // generalized Petersen GP(n,k)
  int gp[][2]={{5,2},{7,2},{8,3},{10,2},{10,3},{12,5},{13,5},{15,4},{12,2},{9,2}};
  for(int i=0;i<10;i++){ int N=gp[i][0],k=gp[i][1]; memset(&g,0,sizeof g); g.n=2*N; for(int j=0;j<N;j++){addE(&g,j,(j+1)%N); addE(&g,j,N+j); addE(&g,N+j,N+(j+k)%N);} sprintf(nm,"GP(%d,%d)",N,k); rep(nm,&g);}
  // theta graphs with path length L between two hubs, k paths
  for(int L=3;L<=5;L++) for(int k=3;k<=8;k+=5){ memset(&g,0,sizeof g); int n=2; for(int j=0;j<k;j++){ int prev=0; for(int s=1;s<L;s++){ addE(&g,prev,n); prev=n; n++; } addE(&g,prev,1);} g.n=n; sprintf(nm,"theta L=%d k=%d",L,k); rep(nm,&g);}
  // Petersen with a pendant at every vertex
  memset(&g,0,sizeof g); g.n=20; for(int i=0;i<5;i++){addE(&g,i,(i+1)%5); addE(&g,i,i+5); addE(&g,5+i,5+(i+2)%5);} for(int i=0;i<10;i++) addE(&g,i,10+i); rep("Petersen+pendants",&g);
  // Petersen with each edge subdivided? (n=25)
  { int e[15][2],ne=0; for(int i=0;i<5;i++){e[ne][0]=i;e[ne][1]=(i+1)%5;ne++; e[ne][0]=i;e[ne][1]=i+5;ne++; e[ne][0]=5+i;e[ne][1]=5+(i+2)%5;ne++;}
    memset(&g,0,sizeof g); g.n=25; for(int j=0;j<15;j++){ addE(&g,e[j][0],10+j); addE(&g,10+j,e[j][1]); } rep("Petersen subdivided",&g); }
  return 0; }
