module
public import LeapsInBounds.Proofs.B314.WeightData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem AboveTo10 (i:ℕ) (u:i<10) : AboveOK i := by
  interval_cases i <;> decide +kernel
theorem Aboveabsurd {A:M} {S:Finset V} (h:Avoid A) (b:Within A S AboveBand)
    (ne:(S:Finset V).Nonempty) : False :=
  conclude (checked marked_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ AboveTo10) (Fnn _ _ _ _) (by simp [F])
    (by decide) (Rsample h ne) (by decide +kernel)
