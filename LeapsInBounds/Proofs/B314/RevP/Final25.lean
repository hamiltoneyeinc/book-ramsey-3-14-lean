module
public import LeapsInBounds.Proofs.B314.FastP.R25.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root25 : solved 18 :=
  CoreBridge.close (FastP.R25.compose (Dead 18) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded25 : Phase11.Excluded 18 := Phase11.excluded_of_solved root25
