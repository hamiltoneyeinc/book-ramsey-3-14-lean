module
public import LeapsInBounds.Proofs.B314.FastP.R3.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Wide
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root3 : solved 26 :=
  CoreBridge.close (FastP.R3.compose (Dead 26) CoreBridge.wideBack CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded3 : Phase11.Excluded 26 := Phase11.excluded_of_solved root3
