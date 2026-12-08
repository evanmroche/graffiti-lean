// print gamma_t DP per tree
#define main main_unused
#include "treescreen.c"
#undef main
int main(){ while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; readg6(line); for(int v=0;v<n;v++) deg[v]=popc(adj[v]); printf("%s %d\n",line,gammat()); } }
