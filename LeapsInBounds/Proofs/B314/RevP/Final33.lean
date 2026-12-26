module
public import LeapsInBounds.Proofs.B314.FastP.R33.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root33 : solved 25 :=
  CoreBridge.close (FastP.R33.compose (Dead 25) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded33 : Phase11.Excluded 25 := Phase11.excluded_of_solved root33
