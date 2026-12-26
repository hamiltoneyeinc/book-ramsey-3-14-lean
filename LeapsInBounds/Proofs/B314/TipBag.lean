module
public import LeapsInBounds.Proofs.B314.Eleven
import all LeapsInBounds.Proofs.B314.Eleven
import all LeapsInBounds.Proofs.B314.WheelDecode
import all LeapsInBounds.Proofs.B314.Star
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def rows45:List (List ℕ):=eval% casesOf 45
theorem eq45 : casesOf 45=rows45:=by decide +kernel
