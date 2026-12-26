module
public import LeapsInBounds.Proofs.B314.FastP.R21.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root21 : solved 13 :=
  CoreBridge.close (FastP.R21.compose (Dead 13) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded21 : Phase11.Excluded 13 := Phase11.excluded_of_solved root21
