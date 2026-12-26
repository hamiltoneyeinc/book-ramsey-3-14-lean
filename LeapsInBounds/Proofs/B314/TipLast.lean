module
public import LeapsInBounds.Proofs.B314.TipLeft
import all LeapsInBounds.Proofs.B314.TipLeft
import all LeapsInBounds.Proofs.B314.Eleven
import all LeapsInBounds.Proofs.B314.WheelDecode
import all LeapsInBounds.Proofs.B314.Star
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def right301:List (List ℕ):=eval% (bags301.drop 2400).flatMap part301
theorem rightOk : (bags301.drop 2400).flatMap part301=right301:=by decide +kernel

theorem lastEq : casesOf 301=left301++right301:=by
  rw [←leftOk,←rightOk,←List.flatMap_append,List.take_append_drop]
  rfl
