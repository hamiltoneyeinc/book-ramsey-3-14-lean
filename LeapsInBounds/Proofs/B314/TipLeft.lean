module
public import LeapsInBounds.Proofs.B314.Eleven
import all LeapsInBounds.Proofs.B314.Eleven
import all LeapsInBounds.Proofs.B314.WheelDecode
import all LeapsInBounds.Proofs.B314.Star
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def bags301:=Profile.Ring12.bags free (12-(tips 301).length) 0

def part301 (ys:List ℕ):=
  let q:=tips 301++ys
  let r:=recover q
  if cap 4 q && r.length == 19 && cap 5 r then [r] else []

def left301:List (List ℕ):=eval% (bags301.take 2400).flatMap part301
theorem leftOk : (bags301.take 2400).flatMap part301=left301:=by decide +kernel
