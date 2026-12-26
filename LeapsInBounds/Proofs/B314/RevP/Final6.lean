module
public import LeapsInBounds.Proofs.B314.FastP.R6.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root6 : solved 20 :=
  CoreBridge.close (FastP.R6.compose (Dead 20) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded6 : Phase11.Excluded 20 := Phase11.excluded_of_solved root6
