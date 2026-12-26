module
public import LeapsInBounds.Proofs.B314.FastP.R20.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root20 : solved 19 :=
  CoreBridge.close (FastP.R20.compose (Dead 19) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded20 : Phase11.Excluded 19 := Phase11.excluded_of_solved root20
