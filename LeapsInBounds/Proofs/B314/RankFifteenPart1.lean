module
public import LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_0:Nat:=eval% number "9&8jI8VOQ'@Q^p8B#tDjeMNIZp',QXbv^<-H7j/qL7eu^-;s#47sIA^HVbpVUAJHq0UR$SIBi#ng,3ScrI8,]((efQQ7F?6BZd)nIuoBrTpEiQ^E$FP'Z^AX@A?h4+s^-N'*a_oi#d^&?D8gEwaQ.aFT,'h0no`u4;iJfUH]0#N)C#=am-b(28JlQ@^3:[s/tHE#;(eR8"
def rest15_0:List Board:=eval% run 15 161 plan15_0 [seed 15]
theorem check15_0:run 15 161 plan15_0 [seed 15]=rest15_0:= by decide +kernel
