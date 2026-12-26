module
public import LeapsInBounds.Proofs.B314.FastP.R10.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root10 : solved 3 :=
  CoreBridge.close (FastP.R10.compose (Dead 3) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded10 : Phase11.Excluded 3 := Phase11.excluded_of_solved root10
