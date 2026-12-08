// read graph6 (n<=11), write all one-vertex extensions (new vertex adjacent to nonempty S)
#include <stdio.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
int main(){ char line[128]; while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; if(!line[0]) continue; int n=line[0]-63; u32 adj[16]={0}; int k=1,bit=6,cur=0;
  for(int j=1;j<n;j++) for(int a=0;a<j;a++){ if(bit==6){ cur=line[k++]-63; bit=0; } if((cur>>(5-bit))&1){ adj[a]|=1u<<j; adj[j]|=1u<<a; } bit++; }
  int N=n+1; for(u32 S=1;S<(1u<<n);S++){ char s[64]; int p=0; s[p++]=63+N; int c=0,b=0; for(int j=1;j<N;j++) for(int i=0;i<j;i++){ int e = (j<n)? ((adj[i]>>j)&1) : ((S>>i)&1); c=(c<<1)|e; b++; if(b==6){ s[p++]=63+c; c=0; b=0; } } if(b){ c<<=(6-b); s[p++]=63+c; } s[p++]='\n'; s[p]=0; fputs(s,stdout); } } }
