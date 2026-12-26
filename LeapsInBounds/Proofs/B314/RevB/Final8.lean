module
public import LeapsInBounds.Proofs.B314.CoreBridge
public import LeapsInBounds.Proofs.B314.FastB.R8.S0
public import LeapsInBounds.Proofs.B314.FastB.R8.S1
public import LeapsInBounds.Proofs.B314.FastB.R8.S2
public import LeapsInBounds.Proofs.B314.FastB.R8.S3
public import LeapsInBounds.Proofs.B314.FastB.R8.S4
public import LeapsInBounds.Proofs.B314.FastB.R8.S5
public import LeapsInBounds.Proofs.B314.FastB.R8.S6

public section
namespace LeapsInBounds.Proofs.B314.Search.Wide
open CoreBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem root8 : solved 2 := by
  have h0 := (left 11 (wideBack FastB.R8.c1) (wideBack FastB.R8.c2) rfl)
  have h1 := (chain (wideBack FastB.R8.c0) h0)
  have h2 := (left 60 (wideBack FastB.R8.c3) (wideBack FastB.R8.c4) rfl)
  have h3 := (left 0 (wideBack FastB.R8.c5) (wideBack FastB.R8.c6) rfl)
  have h4 := (left 6 h2 h3 rfl)
  have h5 := (right 40 h1 h4 rfl)
  have h6 := (left 16 (wideBack FastB.R8.c8) (wideBack FastB.R8.c9) rfl)
  have h7 := (left 7 (wideBack FastB.R8.c7) h6 rfl)
  have h8 := (left 0 (wideBack FastB.R8.c10) (wideBack FastB.R8.c11) rfl)
  have h9 := (left 0 (wideBack FastB.R8.c12) (wideBack FastB.R8.c13) rfl)
  have h10 := (right 156 h8 h9 rfl)
  have h11 := (right 199 h7 h10 rfl)
  have h12 := (right 19 h5 h11 rfl)
  have h13 := (left 0 (wideBack FastB.R8.c15) (wideBack FastB.R8.c16) rfl)
  have h14 := (left 96 (wideBack FastB.R8.c14) h13 rfl)
  have h15 := (left 0 (wideBack FastB.R8.c17) (wideBack FastB.R8.c18) rfl)
  have h16 := (left 0 (wideBack FastB.R8.c19) (wideBack FastB.R8.c20) rfl)
  have h17 := (left 22 h15 h16 rfl)
  have h18 := (left 9 h14 h17 rfl)
  have h19 := (left 0 (wideBack FastB.R8.c22) (wideBack FastB.R8.c23) rfl)
  have h20 := (left 1 (wideBack FastB.R8.c21) h19 rfl)
  have h21 := (left 2 (wideBack FastB.R8.c24) (wideBack FastB.R8.c25) rfl)
  have h22 := (left 2 (wideBack FastB.R8.c26) (wideBack FastB.R8.c27) rfl)
  have h23 := (left 0 h21 h22 rfl)
  have h24 := (left 7 h20 h23 rfl)
  have h25 := (left 22 h18 h24 rfl)
  have h26 := (right 100 h12 h25 rfl)
  have h27 := (left 28 (wideBack FastB.R8.c29) (wideBack FastB.R8.c30) rfl)
  have h28 := (right 5 (wideBack FastB.R8.c28) h27 rfl)
  have h29 := (left 0 (wideBack FastB.R8.c31) (wideBack FastB.R8.c32) rfl)
  have h30 := (left 0 (wideBack FastB.R8.c33) (wideBack FastB.R8.c34) rfl)
  have h31 := (right 124 h29 h30 rfl)
  have h32 := (chain h28 h31)
  have h33 := (left 0 (wideBack FastB.R8.c36) (wideBack FastB.R8.c37) rfl)
  have h34 := (left 159 (wideBack FastB.R8.c35) h33 rfl)
  have h35 := (left 0 (wideBack FastB.R8.c38) (wideBack FastB.R8.c39) rfl)
  have h36 := (left 9 (wideBack FastB.R8.c40) (wideBack FastB.R8.c41) rfl)
  have h37 := (left 0 h35 h36 rfl)
  have h38 := (left 153 h34 h37 rfl)
  have h39 := (right 118 h32 h38 rfl)
  have h40 := (left 22 (wideBack FastB.R8.c43) (wideBack FastB.R8.c44) rfl)
  have h41 := (left 0 (wideBack FastB.R8.c42) h40 rfl)
  have h42 := (left 5 (wideBack FastB.R8.c45) (wideBack FastB.R8.c46) rfl)
  have h43 := (left 5 (wideBack FastB.R8.c47) (wideBack FastB.R8.c48) rfl)
  have h44 := (left 10 h42 h43 rfl)
  have h45 := (left 0 h41 h44 rfl)
  have h46 := (left 0 (wideBack FastB.R8.c50) (wideBack FastB.R8.c51) rfl)
  have h47 := (left 41 (wideBack FastB.R8.c49) h46 rfl)
  have h48 := (left 0 (wideBack FastB.R8.c52) (wideBack FastB.R8.c53) rfl)
  have h49 := (left 38 (wideBack FastB.R8.c54) (wideBack FastB.R8.c55) rfl)
  have h50 := (chain h48 h49)
  have h51 := (left 48 h47 h50 rfl)
  have h52 := (left 47 h45 h51 rfl)
  have h53 := (left 114 h39 h52 rfl)
  have h54 := (chain h26 h53)
  exact CoreBridge.close h54
theorem excluded8 : Phase11.Excluded 2 := Phase11.excluded_of_solved root8
