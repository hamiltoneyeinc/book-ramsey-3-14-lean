module
public import LeapsInBounds.Proofs.B314.Deg8Part11
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Deg8To13 (i:ℕ) (u:i<13) : Deg8OK i := by
  by_cases a:i<11
  · exact Deg8To11 i a
  have : 11≤ i := by omega
  interval_cases i <;> decide +kernel
