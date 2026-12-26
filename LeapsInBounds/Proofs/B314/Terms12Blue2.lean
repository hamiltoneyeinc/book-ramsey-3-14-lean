module
public import LeapsInBounds.Proofs.B314.PairData
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem Bridge12Q0start (i:ℕ) (u:i<2) : Bridge12Q0fn i=groupAt Bridge12Q0vals i := by
  interval_cases i <;> decide +kernel
