module
public import LeapsInBounds.Proofs.B314.FastP.R26.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root26 : solved 28 :=
  CoreBridge.close (FastP.R26.compose (Dead 28) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded26 : Phase11.Excluded 28 := Phase11.excluded_of_solved root26
