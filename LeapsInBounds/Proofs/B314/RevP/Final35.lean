module
public import LeapsInBounds.Proofs.B314.FastP.R35.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root35 : solved 33 :=
  CoreBridge.close (FastP.R35.compose (Dead 33) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded35 : Phase11.Excluded 33 := Phase11.excluded_of_solved root35
