// max lavg by path number p (all radii), and same restricted to cores (c(v)=2l-t >= thr for all v)
#include "lib.h"
int main(int argc,char**argv){ char line[256]; double mx[20]={0}, mxc[20]={0}; char w[20][64], wc[20][64]; long cnt[20]={0}, cc[20]={0}; int thr=atoi(argv[1]);
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); int p=I.p; double la=(double)I.L/n; cnt[p]++;
    if(la>mx[p]){mx[p]=la; strncpy(w[p],line,63);} int core=1; for(int v=0;v<n;v++) if(2*I.l[v]-I.t[v]<thr) core=0; if(core){ cc[p]++; if(la>mxc[p]){mxc[p]=la; strncpy(wc[p],line,63);} } }
  for(int p=2;p<20;p++) if(cnt[p]) printf("p=%d: graphs %ld max lavg %.4f [%s] | cores(c>=%d) %ld max lavg %.4f [%s]\n",p,cnt[p],mx[p],w[p],thr,cc[p],mxc[p],wc[p]);
}
