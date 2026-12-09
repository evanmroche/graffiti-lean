// Enumerate E1485 models x = (y*x)*(x*(z*y)) of size N, with least-number heuristic.
// T[a][b] = a*b.  Usage: ./enum N [maxmodels] [random_seed]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 32
int N; int T[MX][MX];
int trail[MX*MX*2][2]; int tp=0;
int qu[MX*MX*4][2]; int qh,qt;
long long nmodels=0, maxmodels=-1, nodes=0; int rnd=0;
int order[MX*MX][2]; int fib=0;
static int fiberok(int a,int b,int v){ if(!fib) return 1; int t=(!(a&1) && !(b&1)); return (v&1)==t; }
static int setc(int a,int b,int v){
  if(T[a][b]==v) return 1;
  if(T[a][b]>=0) return 0;
  if(!fiberok(a,b,v)) return 0;
  T[a][b]=v; trail[tp][0]=a; trail[tp][1]=b; tp++;
  qu[qt][0]=a; qu[qt][1]=b; qt++;
  return 1;
}
static int propagate(void){
  while(qh<qt){
    int p=qu[qh][0], q=qu[qh][1]; qh++;
    int v=T[p][q];
    // role yx: y=p,x=q,a=v ; for all z: b=T[z][p], c=T[q][b] => T[v][c]=q
    for(int z=0;z<N;z++){int b=T[z][p]; if(b<0) continue; int c=T[q][b]; if(c<0) continue; if(!setc(v,c,q)) return 0;}
    // role zy: z=p,y=q,b=v ; for all x: a=T[q][x], c=T[x][v] => T[a][c]=x
    for(int x=0;x<N;x++){int a=T[q][x]; if(a<0) continue; int c=T[x][v]; if(c<0) continue; if(!setc(a,c,x)) return 0;}
    // role xb: x=p,b=q,c=v ; for all y,z with T[z][y]==q: a=T[y][p] => T[a][v]=p
    for(int y=0;y<N;y++){int a=T[y][p]; if(a<0) continue; for(int z=0;z<N;z++) if(T[z][y]==q){ if(!setc(a,v,p)) return 0; break; } }
    // role ac: a=p,c=q, value v must equal x: for all x,y with T[y][x]==p and exists z: T[z][y]=b, T[x][b]==q => x==v
    for(int x=0;x<N;x++) for(int y=0;y<N;y++) if(T[y][x]==p){
      for(int z=0;z<N;z++){int b=T[z][y]; if(b<0) continue; if(T[x][b]==q && x!=v) return 0;}
    }
  }
  return 1;
}
static void undo(int to){ while(tp>to){tp--; T[trail[tp][0]][trail[tp][1]]=-1;} }
FILE *out;
static void report(void){
  nmodels++;
  for(int a=0;a<N;a++) for(int b=0;b<N;b++) fprintf(out,"%d%c",T[a][b], (a==N-1&&b==N-1)?'\n':' ');
  fflush(out);
}
static void search(int idx,unsigned mention){
  if(maxmodels>=0 && nmodels>=maxmodels) return;
  nodes++;
  while(idx<N*N && T[order[idx][0]][order[idx][1]]>=0) idx++;
  if(idx==N*N){ report(); return; }
  int a=order[idx][0], b=order[idx][1];
  unsigned m2=mention|(1u<<a)|(1u<<b);
  int vals[MX]; int nv=0;
  int need=-1; if(fib) need=(!(a&1)&&!(b&1));
  int firstun0=-1, firstun1=-1;
  for(int v=0;v<N;v++){
    if(fib && (v&1)!=need) continue;
    if(m2>>v&1) vals[nv++]=v;
    else { if((v&1)==0 && firstun0<0) {firstun0=v; vals[nv++]=v;} else if((v&1)==1 && firstun1<0){firstun1=v; vals[nv++]=v;} }
  }
  if(!fib){ /* plain LNH: single sort */ nv=0; int fu=-1; for(int v=0;v<N;v++){ if(m2>>v&1) vals[nv++]=v; else if(fu<0){fu=v; vals[nv++]=v;} } }
  if(rnd){ for(int i=nv-1;i>0;i--){int j=rand()%(i+1); int t=vals[i]; vals[i]=vals[j]; vals[j]=t;} }
  for(int i=0;i<nv;i++){
    int v=vals[i];
    int save=tp; qh=qt=0;
    if(setc(a,b,v) && propagate()){
      unsigned nm=m2|(1u<<v);
      for(int t=save;t<tp;t++){int x=trail[t][0],y=trail[t][1],w=T[x][y]; nm|=(1u<<x)|(1u<<y)|(1u<<w);}
      search(idx+1,nm);
    }
    undo(save);
    if(maxmodels>=0 && nmodels>=maxmodels) return;
  }
}
int main(int argc,char**argv){
  N=atoi(argv[1]); if(argc>2) maxmodels=atoll(argv[2]); if(argc>3 && atoi(argv[3])>0){rnd=1; srand(atoi(argv[3]));} if(argc>4) fib=atoi(argv[4]);
  out=stdout;
  memset(T,-1,sizeof T);
  // cell order: by max(i,j), then i, then j
  int k=0; for(int m=0;m<N;m++){ for(int i=0;i<=m;i++) for(int j=0;j<=m;j++) if((i>j?i:j)==m){order[k][0]=i;order[k][1]=j;k++;} }
  search(0,0u);
  fprintf(stderr,"N=%d models=%lld nodes=%lld\n",N,nmodels,nodes);
  return 0;
}
