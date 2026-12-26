module
public import LeapsInBounds.Proofs.B314.Bridge12Part12
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge12To15 (i:ℕ) (u:i<15) : Bridge12OK i := by
  by_cases a:i<12
  · exact Bridge12To12 i a
  have : 12≤ i := by omega
  interval_cases i <;> decide +kernel
theorem Bridge12basis_ok {A:M} {S:Finset V} (h:Avoid A) (b:Within A S Bridge12Band) (g:Range A) :
    Nonpos (F A S 6 R6) (totalPack 15 Bridge12Vals) :=
  checked marked_ok h b ⟨by intro; contradiction,fun _ => g.upper⟩ Bridge12To15
