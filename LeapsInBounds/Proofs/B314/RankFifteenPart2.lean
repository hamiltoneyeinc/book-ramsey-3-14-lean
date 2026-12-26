module
public import LeapsInBounds.Proofs.B314.RankFifteenPart1
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart1
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_1:Nat:=eval% number "%p?mpG#FJR8$[o:ZB]PViJ:+HiEw[KdR$cBLXNx*-_Y<UYYng,1e-nofnKbls/loQQgTU%S_N$HuC2L&h:I6mr'd;j2kW67/=S7cj_l_/go2J,BY^B_7Rb_++7FER<J86Ttn]70H.xL91Cd'puv6$ck1o;VbP31xR1).u&(4T$9Xc^eEQSiD6l^pI<mASB7`hY2G_HQ'Gu31?eUTS@qvjb2.HqQ+@Z3$>;S]DPe"
def rest15_1:List Board:=eval% run 15 185 plan15_1 rest15_0
theorem check15_1:run 15 185 plan15_1 rest15_0=rest15_1:= by decide +kernel
