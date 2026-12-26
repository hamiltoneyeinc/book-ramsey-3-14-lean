module
public import LeapsInBounds.Proofs.B314.Terms12Blue4
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge12Q1start (i:ℕ) (u:i<2) : Bridge12Q1fn i=groupAt Bridge12Q1vals i := by
  interval_cases i <;> decide +kernel
