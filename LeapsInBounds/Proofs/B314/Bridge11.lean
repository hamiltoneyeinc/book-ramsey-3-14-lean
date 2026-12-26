module
public import LeapsInBounds.Proofs.B314.Bridge11Part10
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge11To12 (i:ℕ) (u:i<12) : Bridge11OK i := by
  by_cases a:i<10
  · exact Bridge11To10 i a
  have : 10≤ i := by omega
  interval_cases i <;> decide +kernel
theorem Bridge11basis_ok {A:M} {S:Finset V} (h:Avoid A) (b:Within A S Bridge11Band) (_g:Range A) :
    Nonpos (F A S 6 R6) (totalPack 12 Bridge11Vals) :=
  checked marked_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ Bridge11To12
