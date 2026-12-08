// Screen many open WOWII conjectures over graphs given as graph6 on stdin.
// Usage: screen < file.g6   (prints summary; violations to viol_<tag>.txt)
#include "ginv.h"
#define NC 128
typedef struct { const char*name; long app, viol; double minslack; char ex[80]; FILE*f; } Stat;
static Stat st[NC]; static int nst=0;
static const char*TAG="x";
static int sid(const char*name){ for(int i=0;i<nst;i++) if(!strcmp(st[i].name,name)) return i; st[nst].name=name; st[nst].minslack=1e18; st[nst].app=0; st[nst].viol=0; st[nst].f=0; return nst++; }
static G_t G; static char curline[128];
static void rec(const char*name, double slack){ // slack = lhs - rhs, should be >= 0
  int i=sid(name); st[i].app++;
  if(slack<st[i].minslack){ st[i].minslack=slack; strncpy(st[i].ex,curline,79); }
  if(slack< -1e-9){ st[i].viol++; if(st[i].viol<=50){ if(!st[i].f){ char fn[128]; sprintf(fn,"viol/%s_%s.txt",TAG,name); st[i].f=fopen(fn,"w"); } fprintf(st[i].f,"%s slack=%.6f\n",curline,slack); fflush(st[i].f);} }
}
static void recImp(const char*name, int hyp, int concl){ // implication hyp => concl
  int i=sid(name); if(!hyp) return; st[i].app++;
  double slack = concl?1:-1; if(slack<st[i].minslack){ st[i].minslack=slack; strncpy(st[i].ex,curline,79);}
  if(!concl){ st[i].viol++; if(st[i].viol<=50){ if(!st[i].f){ char fn[128]; sprintf(fn,"viol/%s_%s.txt",TAG,name); st[i].f=fopen(fn,"w"); } fprintf(st[i].f,"%s\n",curline); fflush(st[i].f);} }
}
static double distavgSet(const G_t*g,u32 S){ // def 109: avg of d(S,v)>0 over v
  double s=0; int c=0; for(int v=0;v<g->n;v++){ if(S>>v&1) continue; int d=INF; u32 t=S; while(t){int u=ctz(t); t&=t-1; if(g->dist[u][v]<d) d=g->dist[u][v];} s+=d; c++; } return c? s/c : 0; }
static double distavgSV(const G_t*g,u32 S){ // def 95: avg of all d(s,v)>0, s in S, v in V
  double s=0; int c=0; u32 t=S; while(t){int u=ctz(t); t&=t-1; for(int v=0;v<g->n;v++) if(g->dist[u][v]>0){ s+=g->dist[u][v]; c++; } } return c? s/c:0; }
static double distavgWithin(const G_t*g,u32 S){ // avg of nonzero distances between vertices of S (ordered pairs)
  double s=0; int c=0; for(int u=0;u<g->n;u++) if(S>>u&1) for(int v=0;v<g->n;v++) if((S>>v&1) && u!=v){ s+=g->dist[u][v]; c++; } return c? s/c : 0; }
static int distminWithin(const G_t*g,u32 S){ int d=INF; for(int u=0;u<g->n;u++) if(S>>u&1) for(int v=u+1;v<g->n;v++) if(S>>v&1) if(g->dist[u][v]<d) d=g->dist[u][v]; return d; }
static int distmaxWithin(const G_t*g,u32 S){ int d=0; for(int u=0;u<g->n;u++) if(S>>u&1) for(int v=u+1;v<g->n;v++) if(S>>v&1) if(g->dist[u][v]>d) d=g->dist[u][v]; return d; }
static int eccSet(const G_t*g,u32 S){ int mx=0; for(int v=0;v<g->n;v++){ if(S>>v&1) continue; int d=INF; u32 t=S; while(t){int u=ctz(t); t&=t-1; if(g->dist[u][v]<d) d=g->dist[u][v];} if(d>mx) mx=d; } return mx; }
static int pN(const G_t*g,u32 S){ int c=0; for(int v=0;v<g->n;v++) if(popc(g->adj[v]&S)==1) c++; return c; }

int main(int argc,char**argv){
  if(argc>1) TAG=argv[1];
  int doSlow = (argc>2)? atoi(argv[2]) : 1;
  system("mkdir -p viol");
  long cnt=0;
  while(fgets(curline,sizeof curline,stdin)){
    curline[strcspn(curline,"\n")]=0; if(!curline[0]) continue;
    readg6(curline,&G); G_t*g=&G; int n=g->n; if(n<2) continue; basic(g); cnt++;
    u32 all=g->all;
    // degrees
    int ds[MAXN]; memcpy(ds,g->deg,sizeof(int)*n); qsort(ds,n,sizeof(int),cmpint);
    int delta=ds[0], Delta=ds[n-1], sigma=ds[1], S2=ds[n-2]; double degavg=2.0*g->m/n;
    u32 M=0,A=0,D2=0,H3=0,L=0,Sup=0,Deven=0; for(int v=0;v<n;v++){ if(g->deg[v]==Delta) M|=1u<<v; if(g->deg[v]==delta) A|=1u<<v; if(g->deg[v]==2) D2|=1u<<v; if(g->deg[v]>=3) H3|=1u<<v; if(g->deg[v]==1) L|=1u<<v; if(g->deg[v]%2==0) Deven|=1u<<v; }
    Sup=Nset(g,L);
    // medians
    double lowmed, upmed, med; if(n%2){ lowmed=upmed=med=ds[n/2]; } else { lowmed=ds[n/2-1]; upmed=ds[n/2]; med=(lowmed+upmed)/2; }
    // modemin
    int freqd[MAXN+1]={0}; for(int v=0;v<n;v++) freqd[g->deg[v]]++; int mf=0; for(int d=0;d<=n;d++) if(freqd[d]>mf) mf=freqd[d]; int modemin=-1; for(int d=0;d<=n;d++) if(freqd[d]==mf){modemin=d;break;}
    // local independence, triangles, K4
    int l[MAXN], T[MAXN], K4[MAXN]; int lmax=0,lmin=INF; double lsum=0; int Tmax=0;
    for(int v=0;v<n;v++){ l[v]=misG(g,g->adj[v]); lsum+=l[v]; if(l[v]>lmax) lmax=l[v]; if(l[v]<lmin) lmin=l[v];
      T[v]=edgesIn(g,g->adj[v]); if(T[v]>Tmax) Tmax=T[v];
      int k4=0; u32 a=g->adj[v]; while(a){ int x=ctz(a); a&=a-1; u32 b=g->adj[x]&a; while(b){ int y=ctz(b); b&=b-1; k4+=popc(g->adj[y]&b); } } K4[v]=k4; }
    double lavg=lsum/n; int freqlmax=0,freqlmin=0,freqTmax=0; for(int v=0;v<n;v++){ if(l[v]==lmax) freqlmax++; if(l[v]==lmin) freqlmin++; if(T[v]==Tmax) freqTmax++; }
    u32 Lmin=0; for(int v=0;v<n;v++) if(l[v]==lmin) Lmin|=1u<<v;
    int K4max=0; for(int v=0;v<n;v++) if(K4[v]>K4max) K4max=K4[v]; int freqK4max=0; for(int v=0;v<n;v++) if(K4[v]==K4max) freqK4max++;
    int ddK4=0; { int seen[256]={0}; for(int v=0;v<n;v++){ if(!seen[K4[v]]){seen[K4[v]]=1; ddK4++;} } }
    // distance-based per vertex
    int de[MAXN], dodd[MAXN], hor[MAXN], ehor[MAXN], ohor[MAXN], Td[MAXN]; int demax=0, demin=INF, Tdmin=INF, Tdmax=0; double eccavg=0;
    for(int v=0;v<n;v++){ de[v]=0; dodd[v]=0; Td[v]=0; hor[v]=ehor[v]=ohor[v]=0;
      for(int w=0;w<n;w++){ int d=g->dist[v][w]; if(d%2==0) de[v]++; else dodd[v]++; Td[v]+=d; }
      for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(g->adj[a]>>b&1){ int da=g->dist[v][a], db=g->dist[v][b]; if(da==db){ hor[v]++; if(da%2==0) ehor[v]++; else ohor[v]++; } }
      if(de[v]>demax) demax=de[v]; if(de[v]<demin) demin=de[v]; if(Td[v]<Tdmin) Tdmin=Td[v]; if(Td[v]>Tdmax) Tdmax=Td[v]; eccavg+=g->ecc[v]; }
    eccavg/=n;
    int maxOddDiff=-INF; for(int v=0;v<n;v++){ int x=dodd[v]-ohor[v]; if(x>maxOddDiff) maxOddDiff=x; }
    int maxEvenDiff=-INF; for(int v=0;v<n;v++){ int x=de[v]-ehor[v]; if(x>maxEvenDiff) maxEvenDiff=x; }
    // edge neighbourhoods N(e) = N(u) u N(v)
    int Nemax=0, Nemin=INF; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(g->adj[a]>>b&1){ int s=popc(g->adj[a]|g->adj[b]); if(s>Nemax) Nemax=s; if(s<Nemin) Nemin=s; }
    // radial circles
    int DR=0; int maxER=0; int Rord_min=INF, Rord_max=0;
    for(int c=0;c<n;c++) if(g->C>>c&1){ u32 R=0; for(int v=0;v<n;v++) if(g->dist[c][v]==g->rad) R|=1u<<v; u32 t=R; while(t){int v=ctz(t); t&=t-1; if(g->deg[v]>DR) DR=g->deg[v];} int e=edgesIn(g,R); if(e>maxER) maxER=e; }
    // G2
    G_t H; memset(&H,0,sizeof H); H.n=n; for(int v=0;v<n;v++){ for(int w=0;w<n;w++) if(w!=v && g->dist[v][w]<=2) H.adj[v]|=1u<<w; } basic(&H);
    int Delta2=0, delta2=INF; for(int v=0;v<n;v++){ if(H.deg[v]>Delta2) Delta2=H.deg[v]; if(H.deg[v]<delta2) delta2=H.deg[v]; }
    u32 M2=0, A2min=0; for(int v=0;v<n;v++){ if(H.deg[v]==Delta2) M2|=1u<<v; if(H.deg[v]==delta2) A2min|=1u<<v; }
    // subset invariants
    SubInv si; subsetInv(g,&si); subsetInv2(g,&si);
    int Ls = (n>=3)? n-si.gammac : 2;
    int A_ = annihilation(g->deg,n,g->m);
    int res = residue(g->deg,n);
    int hk = hhFirstZero(g->deg,n);
    int mG = matching(g,all);
    int cC4=1; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(popc(g->adj[a]&g->adj[b])>=2) cC4=0;
    int isTree = (g->m==n-1);
    int bip = (si.b==n);
    double CW=0; for(int v=0;v<n;v++) CW+=1.0/(1+g->deg[v]);
    u32 cadj[MAXN]; for(int v=0;v<n;v++) cadj[v]=all&~g->adj[v]&~(1u<<v);
    int SWc = degeneracy(cadj,n);
    int pth = pathnumS(g,all);
    int regular = (delta==Delta);
    #define CK(name,lhs,rhs) rec(name,(double)(lhs)-(double)(rhs))
    // ---- conjectures (want lhs >= rhs) ----
    if(g->girth<INF) CK("c136", pth, (1.0+g->girth)/DR);
    // 182: Ls + b >= D(B(G2)) + diam
    { int dB2=0, dB2g=0; for(int v=0;v<n;v++) if(H.B>>v&1){ if(H.deg[v]>dB2) dB2=H.deg[v]; if(g->deg[v]>dB2g) dB2g=g->deg[v]; }
      CK("c182_degG2", Ls+si.b, dB2+g->diam); CK("c182_degG", Ls+si.b, dB2g+g->diam); }
    // 186: Ls + b >= |N(C(G2))| + 2 ecc(C(G2))
    { u32 C2=H.C; int NC2=popc(Nset(&H,C2)), NC2x=popc(Nset(&H,C2)&~C2), NC2g=popc(Nset(g,C2));
      int e2=eccSet(&H,C2), eg=eccSet(g,C2);
      CK("c186_G2", Ls+si.b, NC2+2*e2); CK("c186_G2open", Ls+si.b, NC2x+2*e2); CK("c186_G", Ls+si.b, NC2g+2*eg); }
    // 177-180
    CK("c177", Ls+si.b, 2*si.alpha+sigma);
    CK("c178", Ls+si.b, lmax+Nemax);
    CK("c179", Ls+si.b, Delta+si.gamma+lmax);
    CK("c180", Ls+si.b, 1+si.alpha+demax);
    CK("c169", Ls, 1+demax-demin);
    CK("c76", si.tree, (double)freqTmax/floor(degavg));
    CK("c108", 2*0+demax+2*(si.alphacore/3), si.alpha);
    // gt lower bounds
    CK("c232", si.gammat, 0.5*(g->rad+eccSet(g,g->B)));
    CK("c233", si.gammat, (2.0/3)*(1+eccSet(g,g->B)));
    CK("c235", si.gammat, (2.0/3)*eccSet(g,g->B)+bip);
    CK("c258", si.gammat, 2.0*demax/Ls);
    CK("c259", si.gammat, 2.0*popc(Nset(g,M)&~M)/Ls);
    CK("c260", si.gammat, 2.0*popc(Nset(g,g->B)&~g->B)/Ls);
    CK("c261", si.gammat, 2.0*popc(Nset(g,D2)&~D2)/Ls);
    if(g->girth>=5 && g->girth<INF) CK("c267", si.gammat, ceil(distavgSV(g,A)-1e-9));
    if(g->girth>=5) CK("c267_inclTrees", si.gammat, ceil(distavgSV(g,A)-1e-9));
    CK("c268", si.gammat, floor(1+distavgWithin(g,g->C)+1e-9));
    if(cC4) CK("c269", si.gammat, ceil(1+distavgWithin(g,g->C)-1e-9));
    // gt upper bounds (n>2): write as rhs - gt >= 0
    if(n>2){
      CK("c281", freqlmin+mG, si.gammat);
      CK("c287", hk+mG, si.gammat);
      CK("c298", A_+cC4, si.gammat);
      CK("c299", A_+popc(D2), si.gammat);
      CK("c300", 0.5*(n+freqlmin), si.gammat);
      CK("c302", demin+freqlmax, si.gammat);
      CK("c304", 0.5*(freqlmax+Nemax), si.gammat);
      CK("c305", ceil((2.0/3)*Nemax-1e-9), si.gammat);
      if(doSlow) CK("c308", 0.5*(maxine(g)+Nemin), si.gammat);
    }
    // WTD implications
    recImp("c318", demax>=g->m, si.wtd);
    recImp("c320", demax==Tdmin, si.wtd);
    recImp("c321", eccavg >= Tdmax/3.0 - 1e-9, si.wtd);
    recImp("c323", Nemax <= 1+maxOddDiff, si.wtd);
    recImp("c324", Nemax <= 1+res, si.wtd);
    { u32 ND2=D2|Nset(g,D2); recImp("c325", Nemin <= 1+ncomp(g,ND2), si.wtd); }
    recImp("c326", 3*mG <= edgesIn(g,D2), si.wtd);
    recImp("c328", 4*mG <= freqK4max, si.wtd);
    // 2-domination
    if(n>2){
      CK("c387", n-upmed+1, si.gamma2);
      CK("c394", mG+edgesIn(g,D2)+popc(Lmin), si.gamma2);
      { int cntv=0; for(int v=0;v<n;v++) if(popc(g->adj[v]&M)==1) cntv++; CK("c402", 2*(nisol(g,A)+cntv+si.gammat), si.gamma2); }
      if(doSlow){ reachAll(g); int pc=pathCover(g); CK("c391", pc+1+matching(g,D2)+edgesIn(g,H3), si.gamma2); if(regular) CK("c247", si.gammat, 2*pc);
        int tr = reach_[all]!=0; recImp("c190", 0.5*(Ls+1) <= sigma, tr); recImp("c190_LsAsNminusGc", 0.5*(n-si.gammac+1) <= sigma, tr); }
    }
    // a2 upper bounds (n>3)
    if(n>3){
      int e2A=edgesIn(&H,A2min);
      CK("c435", SWc+ceil((1.0+e2A)/3-1e-9), si.a2);
      CK("c435_alt", SWc+ceil(1.0+e2A/3.0-1e-9), si.a2);
      CK("c439", popc(Nset(g,M))+floor(2*(CW-1)+1e-9), si.a2);
      CK("c442", n-ceil(pathnumS(g,H3)/2.0-1e-9), si.a2);
      { int sd=0; for(int v=0;v<n;v++){ int seen=0; u32 a=g->adj[v]; while(a){int w=ctz(a); a&=a-1; seen|=1<<g->deg[w];} sd+=popc(seen);}
        // alphacore set: recompute intersection
        CK("c443", sd-popc(Nset(g,si.coreMask))-2, si.a2); }
      CK("c444", n-floor(ddK4/2.0), si.a2);
      CK("c446", pN(g,A)+popc(all&~Sup), si.a2);
      CK("c449", popc(all&~H3)+ceil((edgesIn(g,H3)-1)/2.0-1e-9), si.a2);
      CK("c450", pN(g,D2)+popc(all&~Sup)+pN(g,all&~H3), si.a2);
    }
    (void)S2;(void)lowmed;(void)med;(void)modemin;(void)Deven;(void)maxEvenDiff;(void)hor;(void)lavg;(void)Rord_min;(void)Rord_max;(void)maxER;(void)M2;(void)res;(void)isTree;(void)eccavg;
  }
  printf("graphs=%ld\n",cnt);
  for(int i=0;i<nst;i++) printf("%-22s app=%9ld viol=%8ld minslack=%9.4f ex=%s\n",st[i].name,st[i].app,st[i].viol,st[i].minslack,st[i].ex);
  return 0;
}
