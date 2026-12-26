module
public import LeapsInBounds.Proofs.B314.WeightData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge10To12 (i:ℕ) (u:i<12) : Bridge10OK i := by
  interval_cases i <;> decide +kernel
