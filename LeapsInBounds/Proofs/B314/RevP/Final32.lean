module
public import LeapsInBounds.Proofs.B314.FastP.R32.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root32 : solved 30 :=
  CoreBridge.close (FastP.R32.compose (Dead 30) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded32 : Phase11.Excluded 30 := Phase11.excluded_of_solved root32
