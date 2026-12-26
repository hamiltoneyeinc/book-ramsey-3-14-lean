module
public import LeapsInBounds.Proofs.B314.Deg13Part13
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Deg13To15 (i:ℕ) (u:i<15) : Deg13OK i := by
  by_cases a:i<13
  · exact Deg13To13 i a
  have : 13≤ i := by omega
  interval_cases i <;> decide +kernel
