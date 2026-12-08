// Screen the live-register open (no pending review) WOWII conjectures, implementation A.
// Usage: screen2 TAG < file.g6
#include "ginv.h"
#define NC 160
typedef struct { const char*name; long app, viol; double minslack; char ex[80]; FILE*f; } Stat;
static Stat st[NC]; static int nst=0;
static const char*TAG="x"; static long dumpTight=0;
static int sid(const char*name){ for(int i=0;i<nst;i++) if(!strcmp(st[i].name,name)) return i; st[nst].name=name; st[nst].minslack=1e18; st[nst].app=0; st[nst].viol=0; st[nst].f=0; return nst++; }
static char curline[128];
static void rec(const char*name, double slack){
  int i=sid(name); st[i].app++;
  if(slack<st[i].minslack){ st[i].minslack=slack; strncpy(st[i].ex,curline,79); }
  if(fabs(slack)<1e-9 && dumpTight){ static long tc[NC]; if(tc[i]<dumpTight){ tc[i]++; char fn[128]; sprintf(fn,"tight/%s_%s.txt",TAG,name); FILE*f=fopen(fn,"a"); fprintf(f,"%s\n",curline); fclose(f);} }
  if(slack< -1e-9){ st[i].viol++; if(st[i].viol<=30){ if(!st[i].f){ char fn[128]; sprintf(fn,"viol2/%s_%s.txt",TAG,name); st[i].f=fopen(fn,"w"); } fprintf(st[i].f,"%s slack=%.6f\n",curline,slack); fflush(st[i].f);} }
}
static void recImp(const char*name, int hyp, int concl){
  int i=sid(name); if(!hyp) return; st[i].app++;
  double slack = concl?1:-1; if(slack<st[i].minslack){ st[i].minslack=slack; strncpy(st[i].ex,curline,79);}
  if(!concl){ st[i].viol++; if(st[i].viol<=30){ if(!st[i].f){ char fn[128]; sprintf(fn,"viol2/%s_%s.txt",TAG,name); st[i].f=fopen(fn,"w"); } fprintf(st[i].f,"%s\n",curline); fflush(st[i].f);} }
}
static double distavgSV(const G_t*g,u32 S){ double s=0; int c=0; u32 t=S; while(t){int u=ctz(t); t&=t-1; for(int v=0;v<g->n;v++) if(g->dist[u][v]>0 && g->dist[u][v]<INF){ s+=g->dist[u][v]; c++; } } return c? s/c:0; }
static int eccSet(const G_t*g,u32 S){ int mx=0; for(int v=0;v<g->n;v++){ if(S>>v&1) continue; int d=INF; u32 t=S; while(t){int u=ctz(t); t&=t-1; if(g->dist[u][v]<d) d=g->dist[u][v];} if(d>mx) mx=d; } return mx; }
static int cntExactlyOne(const G_t*g,u32 S){ int c=0; for(int v=0;v<g->n;v++) if(popc(g->adj[v]&S)==1) c++; return c; }
static int cntExactlyOneOutside(const G_t*g,u32 S){ int c=0; for(int v=0;v<g->n;v++) if(!(S>>v&1) && popc(g->adj[v]&S)==1) c++; return c; }
static int largestComp(const G_t*g,u32 S){ int best=0; while(S){ u32 seen=S&-S, fr=seen; while(fr){ u32 nx=Nset(g,fr)&S&~seen; seen|=nx; fr=nx; } if(popc(seen)>best) best=popc(seen); S&=~seen; } return best; }
static int minDegIn(const G_t*g,u32 S){ if(!S) return 0; int md=INF; u32 t=S; while(t){int v=ctz(t); t&=t-1; int d=popc(g->adj[v]&S); if(d<md) md=d;} return md; }
static int maxDegIn(const G_t*g,u32 S){ int md=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; int d=popc(g->adj[v]&S); if(d>md) md=d;} return md; }
static int domIn(const G_t*g,u32 S){ // domination number of G[S]
  if(!S) return 0; int k=popc(S); int idx[MAXN]; int c=0; u32 t=S; while(t){ idx[c++]=ctz(t); t&=t-1; }
  int best=k; for(u32 m=1;m<(1u<<k);m++){ int pc=popc(m); if(pc>=best) continue; u32 D=0; for(int i=0;i<k;i++) if(m>>i&1) D|=1u<<idx[i]; u32 cl=D|(Nset(g,D)&S); if(cl==S) best=pc; } return best; }
static int vconn(const G_t*g){ // vertex connectivity
  int n=g->n; int best=n-1; // complete graph convention
  for(u32 X=0;X<(1u<<n);X++){ int k=popc(X); if(k>=best) continue; u32 R=g->all&~X; if(popc(R)<2) continue; if(!connectedMask(g,R)) best=k; }
  return best; }
static int WPc(const int*degsorted,int n){ int best=0; for(int k=1;k<=n;k++) if(k+degsorted[k-1]<=n) best=k; return best; }
static int pcCache; static int pcDone; static G_t*pcG;
static int getPC(){ if(!pcDone){ reachAll(pcG); pcCache=pathCover(pcG); pcDone=1; } return pcCache; }

int main(int argc,char**argv){
  if(argc>1) TAG=argv[1]; if(argc>2) dumpTight=atol(argv[2]);
  system("mkdir -p viol2 tight");
  long cnt=0; static G_t G, Gc, H;
  while(fgets(curline,sizeof curline,stdin)){
    curline[strcspn(curline,"\n")]=0; if(!curline[0]) continue;
    readg6(curline,&G); G_t*g=&G; int n=g->n; if(n<2) continue; basic(g); cnt++;
    u32 all=g->all; pcDone=0; pcG=g;
    memset(&Gc,0,sizeof Gc); Gc.n=n; for(int v=0;v<n;v++) Gc.adj[v]=all&~g->adj[v]&~(1u<<v); basic(&Gc);
    memset(&H,0,sizeof H); H.n=n; for(int v=0;v<n;v++){ for(int w=0;w<n;w++) if(w!=v && g->dist[v][w]<=2) H.adj[v]|=1u<<w; } basic(&H);
    int ds[MAXN]; memcpy(ds,g->deg,sizeof(int)*n); qsort(ds,n,sizeof(int),cmpint);
    int delta=ds[0], Delta=ds[n-1], sigma=ds[1];
    u32 M=0,A=0,D2=0,B2=0,H3=0,P=0,Hhalf=0,Aleq=0; for(int v=0;v<n;v++){ int d=g->deg[v]; if(d==Delta) M|=1u<<v; if(d==delta) A|=1u<<v; if(d==2) D2|=1u<<v; if(d<=2) B2|=1u<<v; if(d>=3) H3|=1u<<v; if(d==1) P|=1u<<v; if(2*d>n) Hhalf|=1u<<v; if(2*d<=n) Aleq|=1u<<v; }
    u32 NP=Nset(g,P), NNP=Nset(g,NP), Sup=NP;
    int freqd[MAXN+1]={0}; for(int v=0;v<n;v++) freqd[g->deg[v]]++; int mf=0; for(int d=0;d<=n;d++) if(freqd[d]>mf) mf=freqd[d]; int modemin=-1; for(int d=0;d<=n;d++) if(freqd[d]==mf){modemin=d;break;}
    u32 Mmode=0; for(int v=0;v<n;v++) if(g->deg[v]==modemin) Mmode|=1u<<v;
    double lowmedc; { int dc[MAXN]; for(int v=0;v<n;v++) dc[v]=n-1-g->deg[v]; qsort(dc,n,sizeof(int),cmpint); lowmedc = (n%2)? dc[n/2] : dc[n/2-1]; }
    int l[MAXN], lc[MAXN], T[MAXN], K4[MAXN]; int lmin=INF, lcmin=INF, lcmax=0, Tmax=0, Tmin=INF;
    for(int v=0;v<n;v++){ l[v]=misG(g,g->adj[v]); if(l[v]<lmin) lmin=l[v]; lc[v]=misG(&Gc,Gc.adj[v]); if(lc[v]<lcmin) lcmin=lc[v]; if(lc[v]>lcmax) lcmax=lc[v];
      T[v]=edgesIn(g,g->adj[v]); if(T[v]>Tmax) Tmax=T[v]; if(T[v]<Tmin) Tmin=T[v];
      int k4=0; u32 a=g->adj[v]; while(a){ int x=ctz(a); a&=a-1; u32 b=g->adj[x]&a; while(b){ int y=ctz(b); b&=b-1; k4+=popc(g->adj[y]&b); } } K4[v]=k4; }
    u32 Lmin=0; int freqlcmin=0, freqlcmax=0, freqTmax=0; u32 Tminset=0; for(int v=0;v<n;v++){ if(l[v]==lmin) Lmin|=1u<<v; if(lc[v]==lcmin) freqlcmin++; if(lc[v]==lcmax) freqlcmax++; if(T[v]==Tmax) freqTmax++; if(T[v]==Tmin) Tminset|=1u<<v; }
    int ddT=0, ddK4=0, sumK4=0; { int s1[64]={0}, s2[256]={0}; for(int v=0;v<n;v++){ if(!s1[T[v]]){s1[T[v]]=1; ddT++;} if(!s2[K4[v]]){s2[K4[v]]=1; ddK4++;} sumK4+=K4[v]; } }
    int de[MAXN], dodd[MAXN], Td[MAXN]; int demax=0, demin=INF, Tdmin=INF, Tdmax=0; int minEO=INF;
    for(int v=0;v<n;v++){ de[v]=0; dodd[v]=0; Td[v]=0; for(int w=0;w<n;w++){ int d=g->dist[v][w]; if(d%2==0) de[v]++; else dodd[v]++; Td[v]+=d; }
      if(de[v]>demax) demax=de[v]; if(de[v]<demin) demin=de[v]; if(Td[v]<Tdmin) Tdmin=Td[v]; if(Td[v]>Tdmax) Tdmax=Td[v]; if(de[v]-dodd[v]<minEO) minEO=de[v]-dodd[v]; }
    double dispavg=0; for(int v=0;v<n;v++){ int seen=0; u32 a=g->adj[v]; while(a){int w=ctz(a); a&=a-1; seen|=1<<g->deg[w];} dispavg+=popc(seen);} dispavg/=n;
    // complement edge neighbourhoods
    int NcEmax=-1, NcEmin=INF; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(Gc.adj[a]>>b&1){ int s=popc(Gc.adj[a]|Gc.adj[b]); if(s>NcEmax) NcEmax=s; if(s<NcEmin) NcEmin=s; }
    int mc=Gc.m;
    SubInv si; subsetInv(g,&si); subsetInv2(g,&si);
    int Ls=(n>=3)? n-si.gammac : 2;
    int A_=annihilation(g->deg,n,g->m);
    int res=residue(g->deg,n);
    int hk=hhFirstZero(g->deg,n);
    int muG=matching(g,all);
    int cC4=1; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(popc(g->adj[a]&g->adj[b])>=2) cC4=0;
    int bip=(si.b==n);
    u32 cadj[MAXN]; for(int v=0;v<n;v++) cadj[v]=Gc.adj[v]; int SWc=degeneracy(cadj,n);
    int WP=WPc(ds,n);
    u32 Dnd=0; for(int v=0;v<n;v++) for(int u=0;u<n;u++) if(u!=v){ u32 Nu=g->adj[u]|(1u<<u), Nv=g->adj[v]|(1u<<v); if((Nu&Nv)==Nu){ Dnd|=1u<<v; break; } }
    u32 A1=0; { u32 nonmin=all&~A; for(int v=0;v<n;v++) if(popc(g->adj[v]&nonmin)==1) A1|=1u<<v; }
    #define CK(name,lhs,rhs) rec(name,(double)(lhs)-(double)(rhs))
    // ---- Ls / b / Hamiltonian
    { u32 C2=H.C; int NC2=popc(Nset(&H,C2)), NC2c=popc(Nset(&H,C2)|C2), NC2g=popc(Nset(g,C2)); int e2=eccSet(&H,C2), eg=eccSet(g,C2);
      CK("c186_G2", Ls+si.b, NC2+2*e2); CK("c186_G2closed", Ls+si.b, NC2c+2*e2); CK("c186_G", Ls+si.b, NC2g+2*eg); }
    CK("c180", Ls+si.b, 1+si.alpha+demax);
    if(n>2 || 1){ reachAll(g); int tr=reach_[all]!=0; recImp("c190", 0.5*(Ls+1)<=sigma, tr);
      // 213: 2 + lowmed(Gc) <= gamma2(Gc) => traceable
      { SubInv sc; subsetInv(&Gc,&sc); recImp("c213", 2+lowmedc <= sc.gamma2, tr); } }
    // ---- total domination
    CK("c232", si.gammat, 0.5*(g->rad+eccSet(g,g->B)));
    if(g->girth>=5 && g->girth<INF) CK("c267", si.gammat, ceil(distavgSV(g,A)-1e-9));
    if(delta==Delta) CK("c247", si.gammat, 2*getPC());
    if(n>2){
      CK("c281", freqlcmin+muG, si.gammat);
      CK("c287", hk+matching(&Gc,all), si.gammat);
      CK("c298", A_+cC4, si.gammat);
      CK("c299", A_+popc(D2), si.gammat);
      CK("c302", demin+freqlcmax, si.gammat);
      if(NcEmax>=0) CK("c305", ceil((2.0/3)*NcEmax-1e-9), si.gammat);
      if(NcEmax>=0) CK("c308", 0.5*(maxine(g)+NcEmin), si.gammat);
    }
    recImp("c318", demax>=mc, si.wtd);
    recImp("c320", demax==Tdmin, si.wtd);
    if(NcEmax>=0) recImp("c324", NcEmax<=1+res, si.wtd);
    if(NcEmax>=0){ u32 ND2=D2|Nset(g,D2); recImp("c325", NcEmin<=1+ncomp(g,ND2), si.wtd); }
    // ---- 2-domination (n>2)
    if(n>2){
      int g2=si.gamma2;
      CK("c382b", -1+si.alpha*(delta+popc(A1)), g2);
      CK("c384b", floor(n-ddT/2.0), g2);
      { int qi_f = n/4; if(qi_f<1) qi_f=1; int qi_c=(n+3)/4; int qf=ds[qi_f-1], qc=ds[qi_c-1];
        CK("c389a_floor", popc(Mmode)*(qf+popc(B2))-1, g2); CK("c389a_ceil", popc(Mmode)*(qc+popc(B2))-1, g2); }
      CK("c392b", matching(g,all&~A)+popc(A)+cntExactlyOne(g,D2), g2);
      CK("c392d", muG+matching(g,all&~NNP)+popc(A), g2);
      CK("c392f", muG+matching(g,Nset(g,D2))+cntExactlyOne(g,Nset(g,A)), g2);
      CK("c393b", popc(all&~NNP)+edgesIn(g,NP)+cntExactlyOne(g,NP), g2);
      CK("c393c", popc(all&~NNP)+popc(NP)+cntExactlyOne(g,NP|P), g2);
      CK("c394", muG+edgesIn(g,D2)+popc(Lmin), g2);
      CK("c398", edgesIn(g,all&~NNP)+cntExactlyOne(g,all&~NP)+edgesBetween(g,P,all&~P), g2);
      CK("c399a", WP+floor(misG(g,g->C)/2.0), g2);
      CK("c399c", (2.0/3)*WP+2*popc(Lmin), g2);
      CK("c401a", 1+floor(Tdmax/dispavg+1e-9), g2);
      CK("c401b", floor(3.0*Tdmax/freqTmax+1e-9), g2);
      CK("c402", 2*(nisol(g,A)+cntExactlyOne(g,M)+si.gammat), g2);
    }
    // ---- critical independence (n>2)
    if(n>2){
      // enumerate independent sets
      static unsigned char ind[NS]; ind[0]=1; for(u32 S=1;S<(1u<<n);S++){ int v=ctz(S); u32 Sp=S&(S-1); ind[S]=ind[Sp] && !(g->adj[v]&Sp); }
      int bestd=-INF; for(u32 S=1;S<(1u<<n);S++) if(ind[S]){ int d=popc(S)-popc(Nset(g,S)); if(d>bestd) bestd=d; }
      if(bestd<0) bestd=0; // empty set is independent with d=0
      int bestk=0; u32 Hc=0; for(u32 S=1;S<(1u<<n);S++) if(ind[S]){ int d=popc(S)-popc(Nset(g,S)); if(d==bestd){ int k=popc(S); if(k>bestk){bestk=k; Hc=S;} else if(k==bestk) Hc|=S; } }
      int Hsz=popc(Hc); // if bestd==0 and only empty set, Hsz=0
      int kap=vconn(g);
      CK("c412f", Hsz, matching(g,all&~NP)); if(bip) CK("c412f_bip", Hsz, ncomp(g,all&~NP)+matching(g,all&~NP));
      CK("c413a", Hsz, kap*misG(g,all&~A)+matching(g,NNP));
      CK("c413b", Hsz, kap*largestComp(g,Nset(g,D2)&~D2)+popc(P));
      CK("c415a", Hsz, (cntExactlyOneOutside(g,D2)-1)*nisol(g,Nset(g,D2)));
      CK("c415b", Hsz, (cntExactlyOneOutside(g,D2)-1)*nisol(g,B2));
      CK("c415c", Hsz, (cntExactlyOneOutside(g,B2)-1)*nisol(g,B2));
    }
    // ---- independent domination (n>3)
    if(n>3){
      int ii=si.gammai;
      { int base=misG(g,all&~A); int e=edgesIn(g,Nset(g,A)); if(base+e*1 < ii) CK("c418b", base+e*getPC(), ii); else CK("c418b", base+e, ii); }
      CK("c418c_core", misG(g,all&~A)+edgesIn(g,Nset(g,A))+popc(A&si.coreMask), ii);
      { int gd=domIn(g,all&~M); CK("c422b", misG(g,M)+gd*gd, ii); }
      CK("c422c", misG(g,Aleq)+2*(maxDegIn(g,all&~Aleq)/3), ii);
      CK("c425d_set", popc(Tminset)+sumK4+domIn(g,all&~NP), ii);
      CK("c425d_val", Tmin+sumK4+domIn(g,all&~NP), ii);
      CK("c425e_set", 4*popc(Tminset)+edgesIn(g,Dnd), ii);
      CK("c425e_val", 4*Tmin+edgesIn(g,Dnd), ii);
      CK("c432a", A_+minEO, ii);
      CK("c432b", popc(all&~NP)+minEO*bip, ii);
      if(M!=all){ int dm=minDegIn(g,all&~M); CK("c434c", dm+1+SWc, ii); if(delta==1) CK("c434c_d1", dm+SWc, ii); }
      { u32 NB=g->B|Nset(g,g->B); CK("c434d", SWc-ncomp(g,NB)+2, ii); }
      CK("c434e", SWc-eccSet(g,g->C)+2, ii);
    }
    // ---- 2-independence (n>3)
    if(n>3){
      int a2=si.a2; int e2A=edgesIn(&H,H.deg[0]>=0? ({u32 m=0; int md=INF; for(int v=0;v<n;v++) if(H.deg[v]<md) md=H.deg[v]; for(int v=0;v<n;v++) if(H.deg[v]==md) m|=1u<<v; m;}) : 0);
      CK("c435", SWc+ceil((1.0+e2A)/3-1e-9), a2);
      CK("c435_SWplus1", SWc+1+ceil((1.0+e2A)/3-1e-9), a2);
      CK("c436c", hk*WP+maxDegIn(g,Dnd), a2);
      CK("c444", n-ddK4/2, a2);
      CK("c446", cntExactlyOne(g,A)+popc(all&~Sup), a2);
      { int base=popc(Hhalf)+edgesIn(g,all&~Hhalf); if(base+1<a2) CK("c448a", base+getPC(), a2); else CK("c448a", base+1, a2); }
      { int base=popc(all&~A)+edgesIn(g,Nset(g,Sup)); if(base+1<a2) CK("c448b", base+getPC(), a2); else CK("c448b", base+1, a2); }
      CK("c449", popc(all&~H3)+ceil((edgesIn(g,H3)-1)/2.0-1e-9), a2);
    }
  }
  printf("graphs=%ld\n",cnt);
  for(int i=0;i<nst;i++) printf("%-22s app=%9ld viol=%8ld minslack=%9.4f ex=%s\n",st[i].name,st[i].app,st[i].viol,st[i].minslack,st[i].ex);
  return 0;
}
