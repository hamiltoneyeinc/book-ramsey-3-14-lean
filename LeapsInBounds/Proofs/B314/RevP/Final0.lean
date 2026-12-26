module
public import LeapsInBounds.Proofs.B314.FastP.R0.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root0 : solved 29 :=
  CoreBridge.close (FastP.R0.compose (Dead 29) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded0 : Phase11.Excluded 29 := Phase11.excluded_of_solved root0
