module
public import LeapsInBounds.Proofs.B314.FastP.R28.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root28 : solved 31 :=
  CoreBridge.close (FastP.R28.compose (Dead 31) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded28 : Phase11.Excluded 31 := Phase11.excluded_of_solved root28
