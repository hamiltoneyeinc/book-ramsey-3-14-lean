module
public import LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_0:Nat:=eval% number "')a&^.km:<pM&gHht#Qk]joN]*IT?2h_:Z)4?T;T_JmbHCr,Tn5I<]]k-3>1vf'%)64Q<mamjGQ]eEbsw]b0HM$QP6kjucp$HV>V#YH$aqnPBm/J)O3ZEq55o,Bu9^UFP*/Xt1>rJ67.nwD/,U-MVq<>W-P$TPp.7*qi9,n6rZT?pQsl[NJGveqpt&lLtjPJ.TgsSV`HWaqNRBNY$9j"
def rest8_0:List Board:=eval% run 8 169 plan8_0 [seed 8]
theorem check8_0:run 8 169 plan8_0 [seed 8]=rest8_0:= by decide +kernel
