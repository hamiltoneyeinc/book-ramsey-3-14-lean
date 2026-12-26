module
public import LeapsInBounds.Proofs.B314.Bridge9Part12
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge9To15 (i:ℕ) (u:i<15) : Bridge9OK i := by
  by_cases a:i<12
  · exact Bridge9To12 i a
  have : 12≤ i := by omega
  interval_cases i <;> decide +kernel
theorem Bridge9basis_ok {A:M} {S:Finset V} (h:Avoid A) (b:Within A S Bridge9Band) (_g:Range A) :
    Nonpos (F A S 6 R6) (totalPack 15 Bridge9Vals) :=
  checked marked_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ Bridge9To15
