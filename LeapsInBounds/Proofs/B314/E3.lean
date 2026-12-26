module
public import LeapsInBounds.Proofs.B314.E2
import all LeapsInBounds.Proofs.B314.E2
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p3:Nat:=eval% number "'X$fUZl[*`s.^/6HQ_TZ*E$@d-W`^kNY;_Tln+*iN*Qa((mqJ1xgY/@,x2ogi(M&[.blK)2WK/.g/E`U0SP$uoe_vV9lC#.ai.rR6w+5wwnt)=]_M<*NQ+c,i1wBEg&LDfQ+(Fq'*Ggq-k[7o>giXhwgKr7d7Sfv)Mg;2QQ?W)E1%=?1CTGcc56>nfRH;M2),G;[RBT[L:+6p4p*JXiMRP2H.o=&$B+omin;[O:.T9GC%,_7XwQ#Y0+C+5CjnXW_sKT)L,v+&Aa]sBa%Pg#PV^l/wJVjoQW3-<j[O0bU?]o3B:9*Qv>Cq0n'Xv0Z7ZCgU]:@xEBu'cr$<qT6Md(d0l3WS]jNMYevL9RXniV1FXp70^M,9Y30"
def s3:List Board:=eval% run 11 298 p3 s2
theorem c3:run 11 298 p3 s2=s3:=by decide +kernel
