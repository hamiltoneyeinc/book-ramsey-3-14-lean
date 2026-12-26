module
public import LeapsInBounds.Proofs.B314.Terms9Blue4
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge9Q1start (i:ℕ) (u:i<2) : Bridge9Q1fn i=groupAt Bridge9Q1vals i := by
  interval_cases i <;> decide +kernel
