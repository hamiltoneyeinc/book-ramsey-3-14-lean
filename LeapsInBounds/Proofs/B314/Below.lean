module
public import LeapsInBounds.Proofs.B314.WeightData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem BelowTo11 (i:ℕ) (u:i<11) : BelowOK i := by
  interval_cases i <;> decide +kernel
theorem Belowabsurd {A:M} {S:Finset V} (h:Avoid A) (b:Within A S BelowBand)
    (ne:(S:Finset V).Nonempty) : False :=
  conclude (checked marked_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ BelowTo11) (Fnn _ _ _ _) (by simp [F])
    (by decide) (Rsample h ne) (by decide +kernel)
