module
public import LeapsInBounds.Proofs.B314.WeightData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem GlobalTo8 (i:ℕ) (u:i<8) : GlobalOK i := by
  interval_cases i <;> decide +kernel
