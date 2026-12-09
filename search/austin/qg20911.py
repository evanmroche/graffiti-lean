# Equational theory forced on FINITE models of E20911 (quasigroup form). If it proves x = e,
# every finite model of E20911 is trivial.
from z3 import *
import sys
S=DeclareSort('S'); m=Function('m',S,S,S); ld=Function('ld',S,S,S); rd=Function('rd',S,S,S)
e=Const('e',S); a=Const('a',S)
x,y,z=Consts('x y z',S)
s=Solver(); s.set('timeout',int(sys.argv[1])); s.set('max_memory',1800)
s.add(ForAll([x,y],ld(x,m(x,y))==y), ForAll([x,y],m(x,ld(x,y))==y),
      ForAll([x,y],rd(m(y,x),x)==y), ForAll([x,y],m(rd(y,x),x)==y))
s.add(ForAll([x],m(x,x)==e), ForAll([x],m(x,e)==x))
s.add(ForAll([x,z], m(m(m(z,x),x),z)==ld(e,x)))
s.add(a!=e)
print(s.check())
