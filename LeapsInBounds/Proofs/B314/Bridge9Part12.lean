module
public import LeapsInBounds.Proofs.B314.Bridge9Part10
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge9To12 (i:ℕ) (u:i<12) : Bridge9OK i := by
  by_cases a:i<10
  · exact Bridge9To10 i a
  have : 10≤ i := by omega
  interval_cases i <;> decide +kernel
