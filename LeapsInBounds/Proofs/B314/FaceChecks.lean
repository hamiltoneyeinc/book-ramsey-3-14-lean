module
public import LeapsInBounds.Proofs.B314.Faces
public import LeapsInBounds.Proofs.B314.RateData

@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

theorem firstFour (i:ℕ) (h:i<4):checkFace rates i=true:=by
  interval_cases i <;> decide +kernel
