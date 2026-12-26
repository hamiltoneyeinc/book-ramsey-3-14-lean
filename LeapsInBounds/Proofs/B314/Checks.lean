module
public import LeapsInBounds.Proofs.B314.FaceChecks
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem face_checked:FacePass rates:=by
  apply facePass
  intro i hi
  by_cases e:i<4
  · exact firstFour i e
  have:4 ≤ i:=by omega
  interval_cases i <;> decide +kernel

theorem pair_checked:PairPass rates:=pairPass (by decide +kernel)
