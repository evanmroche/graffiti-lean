#include "../../graffiti/g6.h"
static int eccs(const Graph*g, int*ecc){ // returns radius, fills ecc
  int best=1<<30;
  for(int s=0;s<g->n;s++){
    u64 seen=1ULL<<s, fr=seen; int d=0;
    while(1){ u64 nx=0; u64 f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx)break; seen|=nx; fr=nx; d++; }
    ecc[s]=d; if(d<best) best=d;
  }
  return best;
}
static void distrow(const Graph*g,int s,int*dist){
  for(int i=0;i<g->n;i++) dist[i]=-1; dist[s]=0;
  u64 seen=1ULL<<s, fr=seen; int d=0;
  while(1){ u64 nx=0; u64 f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx)break; d++; u64 t=nx; while(t){int v=ctz(t);t&=t-1;dist[v]=d;} seen|=nx; fr=nx; }
}
static int lloc(const Graph*g,int v){ // C4-free: deg - #edges in N(v)
  u64 N=g->adj[v]; int e=0; u64 t=N; while(t){int u=ctz(t);t&=t-1; e+=popc(g->adj[u]&N);} return popc(N)-e/2; }
#define FORG(fname) FILE*fp=fopen(fname,"r"); char line[256]; Graph G; while(fgets(line,sizeof line,fp)){ line[strcspn(line,"\n")]=0; readg6(line,&G);
#define ENDG } fclose(fp);
static void printg(const Graph*g){ for(int a=0;a<g->n;a++) for(int b=a+1;b<g->n;b++) if(g->adj[a]>>b&1) printf("%d-%d ",a,b); printf("\n"); }
