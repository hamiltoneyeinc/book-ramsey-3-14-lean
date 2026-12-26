module
public import LeapsInBounds.Proofs.B314.FastP.R13.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root13 : solved 23 :=
  CoreBridge.close (FastP.R13.compose (Dead 23) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded13 : Phase11.Excluded 23 := Phase11.excluded_of_solved root13
