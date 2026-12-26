module
public import LeapsInBounds.Proofs.B314.TipLast
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check301 : scan (casesOf 301) 0x6018048220100200400304802400808012004050240080900200900608804803008010020090480241202400802010020 :=by rw [lastEq]; decide +kernel
