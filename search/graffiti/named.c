#include "inv.h"
static void report(const char*name, Graph*g){
  int r=radius(g); int c4=hasC4(g); double l=lavg(g); int p=pathnum(g);
  double rhs = r + (c4?1.0:l);
  printf("%-22s n=%2d rad=%d C4=%d lavg=%.4f path=%d  need>=%.4f  %s\n",name,g->n,r,c4,l,p,rhs, (p < rhs-1e-9)?"*** COUNTEREXAMPLE ***":"ok");
}
int main(){
  Graph g;
  // Petersen
  memset(&g,0,sizeof g); g.n=10; for(int i=0;i<5;i++){addE(&g,i,(i+1)%5); addE(&g,i,i+5); addE(&g,5+i,5+(i+2)%5);} report("Petersen",&g);
  // Hoffman-Singleton: Robertson construction: pentagons P_h, pentagrams Q_i, vertex j of P_h joined to vertex h*i+j of Q_i
  memset(&g,0,sizeof g); g.n=50;
  for(int h=0;h<5;h++) for(int j=0;j<5;j++){ addE(&g,h*5+j,h*5+(j+1)%5); addE(&g,25+h*5+j,25+h*5+(j+2)%5); }
  for(int h=0;h<5;h++) for(int j=0;j<5;j++) for(int i=0;i<5;i++) addE(&g,h*5+j,25+i*5+((h*i+j)%5));
  { int ok=1; for(int v=0;v<50;v++) if(popc(g.adj[v])!=7) ok=0; printf("HoSi 7-regular: %d\n",ok); }
  report("Hoffman-Singleton",&g);
  // Heawood: incidence graph of Fano plane
  memset(&g,0,sizeof g); g.n=14; for(int i=0;i<7;i++){ int L[3]={0,1,3}; for(int k=0;k<3;k++) addE(&g,i,7+((i+L[k])%7)); } report("Heawood",&g);
  // C5
  memset(&g,0,sizeof g); g.n=5; for(int i=0;i<5;i++) addE(&g,i,(i+1)%5); report("C5",&g);
  return 0;
}
