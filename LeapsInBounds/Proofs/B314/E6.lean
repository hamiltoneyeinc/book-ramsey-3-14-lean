module
public import LeapsInBounds.Proofs.B314.E5
import all LeapsInBounds.Proofs.B314.E5
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p6:Nat:=eval% number "$Rv6DYbW>^Gmo>vw*0Vv*4LYW+?l+8?A<-^rj.4Y:K+je7cgBxT'__(>K(l[4VG6+A[*^swtv_.oU84+(limvn;xXw%?/qq:;JAZJe,V1WIiwW;MP%gC9KnJuqXkm9dn*vLl<R,wu;QnoP:qEg=j_7,v76-+5@Vw@>Tm.3cXYt&rU=e.J;OiX',LG,8=dq#F;gL@^1F22YHcKlD/F-Mwuf@pw_HVg126V=Wj1bn+Bue3n>YEDTs^LAm^E*nbvt21ic7Ekd#3qg+P=KnX"
def s6:List Board:=eval% run 11 218 p6 s5
theorem c6:run 11 218 p6 s5=s6:=by decide +kernel
