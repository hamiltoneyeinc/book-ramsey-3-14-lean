module
public import LeapsInBounds.Proofs.B314.FastP.R23.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root23 : solved 34 :=
  CoreBridge.close (FastP.R23.compose (Dead 34) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded23 : Phase11.Excluded 34 := Phase11.excluded_of_solved root23
