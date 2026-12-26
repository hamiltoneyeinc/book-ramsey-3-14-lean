module
public import LeapsInBounds.Proofs.B314.WeightData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem BridgeUTo2 (i:ℕ) (u:i<2) : BridgeUOK i := by
  interval_cases i <;> decide +kernel
theorem BridgeUbasis_ok {A:M} (h:Avoid A) (b:Within A univ BridgeUBand) :
    Nonpos (F A univ 6 U6) (totalPack 2 BridgeUVals) :=
  checked plain_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ BridgeUTo2
