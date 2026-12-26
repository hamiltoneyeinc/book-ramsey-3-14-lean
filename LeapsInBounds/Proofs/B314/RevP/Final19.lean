module
public import LeapsInBounds.Proofs.B314.FastP.R19.JoinCore
public import LeapsInBounds.Proofs.B314.CoreBridge
public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root19 : solved 24 :=
  CoreBridge.close (FastP.R19.compose (Dead 24) CoreBridge.back CoreBridge.chain CoreBridge.left CoreBridge.right)
theorem excluded19 : Phase11.Excluded 24 := Phase11.excluded_of_solved root19
