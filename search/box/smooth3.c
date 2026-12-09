// Rotge-Tenenbaum k=3: for every P-smooth n <= X (u128), compute min of e2=ab+bc+ca over abc=n and count distinct sorted minimizers.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
static int PR[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}; static int NP; static u128 X;
static u128 *divs; static int nd, cap=1<<22;
static int ex[16];
static int cmpu(const void*a,const void*b){ u128 x=*(u128*)a,y=*(u128*)b; return x<y?-1:x>y; }
static u128 isqrt128(u128 m){ u128 r=(u128)sqrtl((long double)m); while(r*r>m) r--; while((r+1)*(r+1)<=m) r++; return r; }
static void p128(u128 x){ char b[64]; int k=0; if(!x){putchar('0');return;} while(x){b[k++]='0'+(int)(x%10); x/=10;} while(k) putchar(b[--k]); }
static long cnt=0, ties=0; static double worst=1e9;
static void process(u128 n){
  nd=1; divs[0]=1; for(int i=0;i<NP;i++){ int c=nd; u128 pp=1; for(int e=1;e<=ex[i];e++){ pp*=PR[i]; for(int b=0;b<c;b++) divs[nd++]=divs[b]*pp; } }
  qsort(divs,nd,sizeof(u128),cmpu); cnt++;
  // start: best over a near cube root
  u128 best=~(u128)0; u128 T[8][3]; int nt=0;
  long double cr=cbrtl((long double)n);
  // order a by closeness to cube root: iterate all a with g(a)<=best
  for(int pass=0;pass<2;pass++){
   for(int i=0;i<nd;i++){ u128 a=divs[i]; if((long double)a>cr*1.0000001L) break; // a is smallest element => a<=cbrt
    u128 m=n/a; long double g=(long double)m+2.0L*sqrtl((long double)a*(long double)n); if(best!=~(u128)0 && g>(long double)best*(1+1e-15L)+1) continue;
    u128 s=isqrt128(m); int lo=0,hi=nd-1,pos=-1; while(lo<=hi){int mid=(lo+hi)/2; if(divs[mid]<=s){pos=mid;lo=mid+1;} else hi=mid-1;}
    for(int j=pos;j>=0;j--){ u128 b=divs[j]; if(b<a) break; if(m%b) continue; u128 c=m/b; u128 f=a*(b+c)+m;
       if(f<best){best=f; nt=0;} if(f==best && nt<8){ int dup=0; for(int t=0;t<nt;t++) if(T[t][0]==a&&T[t][1]==b) dup=1; if(!dup){T[nt][0]=a;T[nt][1]=b;T[nt][2]=c;nt++;} }
       break; }
   }
  }
  if(nt>1){ ties++; printf("TIE n="); p128(n); printf(" e2="); p128(best); for(int t=0;t<nt;t++){ printf(" ("); p128(T[t][0]); printf(","); p128(T[t][1]); printf(","); p128(T[t][2]); printf(")"); } printf("\n"); fflush(stdout); }
}
static void gen(int i,u128 n){ if(i==NP){ if(n>=8) process(n); return; } ex[i]=0; gen(i+1,n); u128 m=n; int e=0; while(m<=X/PR[i]){ m*=PR[i]; e++; ex[i]=e; gen(i+1,m);} ex[i]=0; }
int main(int argc,char**argv){ NP=atoi(argv[1]); long double xx=strtold(argv[2],0); X=(u128)xx; divs=malloc(sizeof(u128)*cap);
  gen(0,1); fprintf(stderr,"numbers=%ld ties=%ld\n",cnt,ties); }
