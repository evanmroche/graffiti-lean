import re
s=open('sa133.c').read()
s=s.replace('Sc s=score(&h);','Sc s=score(&h); nev++;')
s=s.replace('Sc cur=score(&g), best=cur;','long nev=0; Sc cur=score(&g), best=cur;')
s=s.replace('printf("END n=%d','fprintf(stderr,"evals=%ld\\n",nev); printf("END n=%d')
open('sa133dbg.c','w').write(s)
