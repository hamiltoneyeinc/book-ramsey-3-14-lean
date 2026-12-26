module
public import LeapsInBounds.Proofs.B314.Eleven
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check1 : scan (casesOf 1) 0x141502504a0ba1b82c0d40a81 := by decide +kernel
theorem check3 : scan (casesOf 3) 0x281002a0540d00282504a0502004a0941282 := by decide +kernel
