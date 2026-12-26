module
public import LeapsInBounds.Proofs.B314.TipBag
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check45 : scan (casesOf 45) 0x8082205240400901a090a8110010440048280104b0240480120800410024a0a02a05424040004120210120801002004000410820 := by rw [eq45]; decide +kernel
