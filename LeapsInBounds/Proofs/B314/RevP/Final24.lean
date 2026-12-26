module
public import LeapsInBounds.Proofs.B314.FastP.R24.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root24 : solved 27 :=
  CoreBridge.close (FastP.R24.compose (Dead 27) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded24 : Phase11.Excluded 27 := Phase11.excluded_of_solved root24
