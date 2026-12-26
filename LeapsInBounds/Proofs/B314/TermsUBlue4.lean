module
public import LeapsInBounds.Proofs.B314.PairData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem BridgeUQ0start (i:ℕ) (u:i<2) : BridgeUQ0fn i=groupAt BridgeUQ0vals i := by
  interval_cases i <;> decide +kernel
theorem BridgeUQ0end (i:ℕ) (l:2≤ i) (u:i<4) : BridgeUQ0fn i=groupAt BridgeUQ0vals i := by
  interval_cases i <;> decide +kernel
theorem BridgeUQ0_ok {A:M} (h:Avoid A) :
    Nonpos (F A univ 6 U6) (groupSum BridgeUQ0vals) := by
  rw [←sum_eq BridgeUQ0start BridgeUQ0end]
  exact unmarked_pair h Ustage2 Ustage3 Ustage4 Ustage5 (i:=0) (by decide) BridgeUQ0list
