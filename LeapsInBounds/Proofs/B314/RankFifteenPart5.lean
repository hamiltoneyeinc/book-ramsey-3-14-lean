module
public import LeapsInBounds.Proofs.B314.RankFifteenPart4
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart4
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_4:Nat:=eval% number "%0F0g04XCTM_^23b>/]j.Ts:M-6*oBC7)6Bjs[g#wQdFYC>oe5s7m.lW_w*;uG2U[Ek8Y9vi]<^?1=Ki&HD4@Egl>jJ*Qs$(BRxYm],@mlq5*Q#qLSJi#r>lQBL<:XN0b4d0%s/cLe'Rt4me0%rq[6RpTdvqhVUJNAq11c<wK_j0r7&$RQjnd$fKwM;=#J?:$h;hO;i/_qA8:EBEQvH$`)b+>UYAs"
def rest15_4:List Board:=eval% run 15 177 plan15_4 rest15_3
theorem check15_4:run 15 177 plan15_4 rest15_3=rest15_4:= by decide +kernel
