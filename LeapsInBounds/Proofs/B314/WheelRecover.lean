module
public import LeapsInBounds.Proofs.B314.WheelDecode

public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile.Ring12
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem recovery : (products options indices).all recovers = true := by decide +kernel
