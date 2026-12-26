module
public import LeapsInBounds.Proofs.B314.CoreBridge
public import LeapsInBounds.Proofs.B314.FastB.R17.S0
public import LeapsInBounds.Proofs.B314.FastB.R17.S1
public import LeapsInBounds.Proofs.B314.FastB.R17.S2
public import LeapsInBounds.Proofs.B314.FastB.R17.S3
public import LeapsInBounds.Proofs.B314.FastB.R17.S4
public import LeapsInBounds.Proofs.B314.FastB.R17.S5

public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root17 : solved 9 := by
  have h0 := (right 42 (CoreBridge.back FastB.R17.c0) (CoreBridge.back FastB.R17.c1) rfl)
  have h1 := (left 6 (CoreBridge.back FastB.R17.c2) (CoreBridge.back FastB.R17.c3) rfl)
  have h2 := (right 20 h0 h1 rfl)
  have h3 := (left 4 (CoreBridge.back FastB.R17.c4) (CoreBridge.back FastB.R17.c5) rfl)
  have h4 := (left 53 (CoreBridge.back FastB.R17.c7) (CoreBridge.back FastB.R17.c8) rfl)
  have h5 := (left 56 (CoreBridge.back FastB.R17.c6) h4 rfl)
  have h6 := (left 5 h3 h5 rfl)
  have h7 := (right 26 h2 h6 rfl)
  have h8 := (right 6 (CoreBridge.back FastB.R17.c9) (CoreBridge.back FastB.R17.c10) rfl)
  have h9 := (left 0 (CoreBridge.back FastB.R17.c11) (CoreBridge.back FastB.R17.c12) rfl)
  have h10 := (left 38 h8 h9 rfl)
  have h11 := (chain (CoreBridge.back FastB.R17.c13) (CoreBridge.back FastB.R17.c14))
  have h12 := (left 11 (CoreBridge.back FastB.R17.c16) (CoreBridge.back FastB.R17.c17) rfl)
  have h13 := (right 37 (CoreBridge.back FastB.R17.c15) h12 rfl)
  have h14 := (left 17 h11 h13 rfl)
  have h15 := (left 18 h10 h14 rfl)
  have h16 := (right 81 h7 h15 rfl)
  have h17 := (left 17 (CoreBridge.back FastB.R17.c18) (CoreBridge.back FastB.R17.c19) rfl)
  have h18 := (left 75 (CoreBridge.back FastB.R17.c20) (CoreBridge.back FastB.R17.c21) rfl)
  have h19 := (right 19 h17 h18 rfl)
  have h20 := (left 9 (CoreBridge.back FastB.R17.c22) (CoreBridge.back FastB.R17.c23) rfl)
  have h21 := (left 35 (CoreBridge.back FastB.R17.c25) (CoreBridge.back FastB.R17.c26) rfl)
  have h22 := (left 11 (CoreBridge.back FastB.R17.c24) h21 rfl)
  have h23 := (left 0 h20 h22 rfl)
  have h24 := (right 93 h19 h23 rfl)
  have h25 := (left 12 (CoreBridge.back FastB.R17.c27) (CoreBridge.back FastB.R17.c28) rfl)
  have h26 := (right 21 (CoreBridge.back FastB.R17.c30) (CoreBridge.back FastB.R17.c31) rfl)
  have h27 := (right 1 (CoreBridge.back FastB.R17.c29) h26 rfl)
  have h28 := (left 22 h25 h27 rfl)
  have h29 := (right 16 (CoreBridge.back FastB.R17.c32) (CoreBridge.back FastB.R17.c33) rfl)
  have h30 := (left 11 (CoreBridge.back FastB.R17.c35) (CoreBridge.back FastB.R17.c36) rfl)
  have h31 := (left 2 (CoreBridge.back FastB.R17.c34) h30 rfl)
  have h32 := (left 46 h29 h31 rfl)
  have h33 := (left 49 h28 h32 rfl)
  have h34 := (left 19 h24 h33 rfl)
  have h35 := (chain h16 h34)
  exact CoreBridge.close h35
theorem excluded17 : Phase11.Excluded 9 := Phase11.excluded_of_solved root17
