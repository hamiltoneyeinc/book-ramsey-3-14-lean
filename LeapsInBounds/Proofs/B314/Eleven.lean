module
public import LeapsInBounds.Proofs.B314.Star
public import LeapsInBounds.Proofs.B314.WheelDecode

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def I:=List.range 11
def rot (t i:ℕ):=t*2^i%2047
def free:=I.map (rot 341)
def reps:List ℕ:=[0,1,3,5,7,9,11,13,15,33,37,41,45,67,73,75,105,293,301]
def tips (d:ℕ):=I.flatMap fun i =>
  if d.testBit ((i+7)%11) then [] else [rot (if d.testBit i then 307 else 339) i]

def triple (i t:ℕ):=b t i + digit 11 t (i+9) + digit 11 t (i+10)
def countAt (q:List ℕ) (i:ℕ):=17 - (q.map (triple i)).sum
def recover (q:List ℕ):=q ++ I.flatMap fun i => List.replicate (countAt q i) (rot 585 i)

def cap (k:ℕ) (r:List ℕ):=I.all fun i =>
  ((r.map fun t => b t i * digit 11 t (i+k)).sum ≤ 4)

def casesOf (d:ℕ):=
  let ts:=tips d
  (Profile.Ring12.bags free (12-ts.length) 0).flatMap fun ys =>
    let q:=ts++ys
    let r:=recover q
    if cap 4 q && r.length == 19 && cap 5 r then [r] else []

/-- Each eleven-bit field selects the rim positions to compare in one profile. -/
def scan : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | r::rs,v => reject 11 r (I.filter v.testBit) 2 && scan rs (v >>> 11)
