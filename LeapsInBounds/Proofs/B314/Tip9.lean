module
public import LeapsInBounds.Proofs.B314.Eleven
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check9 : scan (casesOf 9) 0x901202104801 := by decide +kernel
theorem check11 : scan (casesOf 11) 0x41a82404809a00024048090120080120841340104a0941240904201 := by decide +kernel
