module
public import LeapsInBounds.Proofs.B314.TermsUBlue4
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem BridgeUQ1start (i:ℕ) (u:i<2) : BridgeUQ1fn i=groupAt BridgeUQ1vals i := by
  interval_cases i <;> decide +kernel
theorem BridgeUQ1end (i:ℕ) (l:2≤ i) (u:i<4) : BridgeUQ1fn i=groupAt BridgeUQ1vals i := by
  interval_cases i <;> decide +kernel
theorem BridgeUQ1_ok {A:M} (h:Avoid A) :
    Nonpos (F A univ 6 U6) (groupSum BridgeUQ1vals) := by
  rw [←sum_eq BridgeUQ1start BridgeUQ1end]
  exact unmarked_pair h Ustage2 Ustage3 Ustage4 Ustage5 (i:=1) (by decide) BridgeUQ1list
