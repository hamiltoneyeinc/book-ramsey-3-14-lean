module
public import LeapsInBounds.Proofs.B314.FastP.R31.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root31 : solved 35 :=
  CoreBridge.close (FastP.R31.compose (Dead 35) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded31 : Phase11.Excluded 35 := Phase11.excluded_of_solved root31
