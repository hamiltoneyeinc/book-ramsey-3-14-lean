module
public import LeapsInBounds.Proofs.B314.FastP.R15.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Wide
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root15 : solved 21 :=
  CoreBridge.close (FastP.R15.compose (Dead 21) CoreBridge.wideBack CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded15 : Phase11.Excluded 21 := Phase11.excluded_of_solved root15
