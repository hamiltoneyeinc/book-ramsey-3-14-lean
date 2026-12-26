module
public import LeapsInBounds.Proofs.B314.RankOnePart1
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankOnePart1
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan1_1:Nat:=eval% number "8@:le<5oeQ1*.`D1/%dwrP`FvdZw`rKnm$;:q?G@lr_`6`/5oB89c^)<%4=O9uGALb,LB+r;W'Kc.14MG&Ep1%xkO'#dgN-]Zc<+vLCa^c:qEsk%1]Y;m4pAupJ9wW9S%;r3fF*pRm8[;3kjqO-v&"
def rest1_1:List Board:=eval% run 1 120 plan1_1 rest1_0
theorem check1_1:run 1 120 plan1_1 rest1_0=rest1_1:= by decide +kernel
