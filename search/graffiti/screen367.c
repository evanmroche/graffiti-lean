// WOWII 367: T tree, n>2, most frequent degree is 2  =>  gamma_t(T) >= 4/3 dd(T).
#include "g6.h"
#define INF 1000000
static int f[64][4];
static void dfs(const Graph*g,int v,int p){
  int s01=0,best01=INF,s2=0,best2=INF,f1=1,f3=0, nch=0;
  // accumulate
  int sumab=0, bestgain=INF, sumb=0, sum02=0, gain02=INF, sum2=0;
  u64 t=g->adj[v]; while(t){ int c=ctz(t); t&=t-1; if(c==p) continue; dfs(g,c,v); nch++;
    int a=f[c][0]<f[c][1]?f[c][0]:f[c][1]; int b=f[c][2]<f[c][3]?f[c][2]:f[c][3];
    int m=a<b?a:b; sumab+=m; if(a-m<bestgain) bestgain=a-m; sumb+=b;
    int m2=f[c][0]<f[c][2]?f[c][0]:f[c][2]; sum02+=m2; if(f[c][0]-m2<gain02) gain02=f[c][0]-m2; sum2+=f[c][2]; }
  if(nch==0){ f[v][0]=INF; f[v][1]=1; f[v][2]=INF; f[v][3]=0; return; }
  f[v][0]= (sumab+bestgain>=INF)?INF: 1+sumab+bestgain;
  f[v][1]= (sumb>=INF)?INF:1+sumb;
  f[v][2]= (sum02+gain02>=INF)?INF: sum02+gain02;
  f[v][3]= (sum2>=INF)?INF:sum2;
  for(int s=0;s<4;s++) if(f[v][s]>INF) f[v][s]=INF;
}
static int gammaT(const Graph*g){ dfs(g,0,-1); return f[0][0]<f[0][2]?f[0][0]:f[0][2]; }
int main(int argc,char**argv){
  char line[256]; long cnt=0,elig=0,viol=0; double minslack=1e9; char ex[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<=2) continue; cnt++;
    int freq[64]={0}; for(int v=0;v<n;v++) freq[popc(g.adj[v])]++;
    int dd=0,mx=0; for(int d=0;d<64;d++){ if(freq[d]) dd++; if(freq[d]>mx) mx=freq[d]; }
    int uniq2 = (freq[2]==mx); for(int d=0;d<64;d++) if(d!=2 && freq[d]==mx) uniq2=0;  // 2 is the unique mode
    int weak2 = (freq[2]==mx); // 2 is a mode
    if(!weak2) continue; elig++;
    int gt=gammaT(&g); double slack=gt-4.0*dd/3.0;
    if(slack<minslack){ minslack=slack; snprintf(ex,256,"%s gt=%d dd=%d uniq2=%d",line,gt,dd,uniq2); }
    if(3*gt<4*dd){ viol++; if(viol<=10) printf("VIOLATION %s n=%d gt=%d dd=%d uniqueMode2=%d\n",line,n,gt,dd,uniq2); }
  }
  printf("trees=%ld eligible(2 is a mode)=%ld violations=%ld minslack=%.3f [%s]\n",cnt,elig,viol,minslack,ex);
}
