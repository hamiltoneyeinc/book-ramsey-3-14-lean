module
public import LeapsInBounds.Proofs.B314.FastP.R29.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root29 : solved 22 :=
  CoreBridge.close (FastP.R29.compose (Dead 22) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded29 : Phase11.Excluded 22 := Phase11.excluded_of_solved root29
