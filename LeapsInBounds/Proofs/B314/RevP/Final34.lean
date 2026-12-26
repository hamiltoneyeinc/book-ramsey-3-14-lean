module
public import LeapsInBounds.Proofs.B314.FastP.R34.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root34 : solved 32 :=
  CoreBridge.close (FastP.R34.compose (Dead 32) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded34 : Phase11.Excluded 32 := Phase11.excluded_of_solved root34
