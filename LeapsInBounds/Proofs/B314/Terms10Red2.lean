module
public import LeapsInBounds.Proofs.B314.Terms10Blue4
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge10Q1start (i:ℕ) (u:i<2) : Bridge10Q1fn i=groupAt Bridge10Q1vals i := by
  interval_cases i <;> decide +kernel
