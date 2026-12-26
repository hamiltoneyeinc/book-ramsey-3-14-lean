module
public import LeapsInBounds.Proofs.B314.CoreBridge
public import LeapsInBounds.Proofs.B314.FastB.R2.S0
public import LeapsInBounds.Proofs.B314.FastB.R2.S1
public import LeapsInBounds.Proofs.B314.FastB.R2.S2

public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root2 : solved 7 := by
  have h0 := (right 51 (CoreBridge.back FastB.R2.c0) (CoreBridge.back FastB.R2.c1) rfl)
  have h1 := (left 4 (CoreBridge.back FastB.R2.c2) (CoreBridge.back FastB.R2.c3) rfl)
  have h2 := (right 6 h0 h1 rfl)
  have h3 := (left 0 (CoreBridge.back FastB.R2.c4) (CoreBridge.back FastB.R2.c5) rfl)
  have h4 := (left 16 (CoreBridge.back FastB.R2.c7) (CoreBridge.back FastB.R2.c8) rfl)
  have h5 := (left 11 (CoreBridge.back FastB.R2.c6) h4 rfl)
  have h6 := (right 66 h3 h5 rfl)
  have h7 := (right 82 h2 h6 rfl)
  have h8 := (left 3 (CoreBridge.back FastB.R2.c9) (CoreBridge.back FastB.R2.c10) rfl)
  have h9 := (left 0 (CoreBridge.back FastB.R2.c12) (CoreBridge.back FastB.R2.c13) rfl)
  have h10 := (left 47 (CoreBridge.back FastB.R2.c11) h9 rfl)
  have h11 := (left 0 h8 h10 rfl)
  have h12 := (left 6 (CoreBridge.back FastB.R2.c14) (CoreBridge.back FastB.R2.c15) rfl)
  have h13 := (left 21 (CoreBridge.back FastB.R2.c17) (CoreBridge.back FastB.R2.c18) rfl)
  have h14 := (left 69 (CoreBridge.back FastB.R2.c16) h13 rfl)
  have h15 := (left 0 h12 h14 rfl)
  have h16 := (left 46 h11 h15 rfl)
  have h17 := (chain h7 h16)
  exact CoreBridge.close h17
theorem excluded2 : Phase11.Excluded 7 := Phase11.excluded_of_solved root2
