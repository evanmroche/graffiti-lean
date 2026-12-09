// Exhaustive k=3: for n in [L0,L1), min of e2=ab+bc+ca over sorted triples abc=n; print n with >=2 minimizers.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;
int main(int argc,char**argv){ u64 L0=strtoull(argv[1],0,10), L1=strtoull(argv[2],0,10); u64 S=1ULL<<23;
  u64 *best=malloc(S*8); unsigned char *cnt=malloc(S); u64 ties=0;
  for(u64 L=L0; L<L1; L+=S){ u64 R=L+S; if(R>L1) R=L1; u64 len=R-L; memset(best,0xff,len*8); memset(cnt,0,len);
    u64 Rm=R-1;
    for(u64 a=1; a*a*a<=Rm; a++){
      for(u64 b=a; a*b*b<=Rm; b++){ u64 ab=a*b, apb=a+b;
        u64 c0=(L+ab-1)/ab; if(c0<b) c0=b; u64 c1=Rm/ab;
        u64 n=ab*c0-L; u64 e=ab+c0*apb;
        for(u64 c=c0;c<=c1;c++,n+=ab,e+=apb){ if(e<best[n]){best[n]=e;cnt[n]=1;} else if(e==best[n]) cnt[n]++; }
      }
    }
    for(u64 i=0;i<len;i++) if(cnt[i]>=2){ ties++; printf("TIE n=%llu e2=%llu count=%d\n",L+i,best[i],cnt[i]); fflush(stdout); }
  }
  fprintf(stderr,"done [%llu,%llu) ties=%llu\n",L0,L1,ties); }
