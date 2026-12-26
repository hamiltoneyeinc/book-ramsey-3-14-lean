module
public import LeapsInBounds.Proofs.B314.FastP.R22.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root22 : solved 12 :=
  CoreBridge.close (FastP.R22.compose (Dead 12) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded22 : Phase11.Excluded 12 := Phase11.excluded_of_solved root22
