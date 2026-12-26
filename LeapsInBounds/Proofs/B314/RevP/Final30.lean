module
public import LeapsInBounds.Proofs.B314.FastP.R30.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root30 : solved 16 :=
  CoreBridge.close (FastP.R30.compose (Dead 16) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded30 : Phase11.Excluded 16 := Phase11.excluded_of_solved root30
