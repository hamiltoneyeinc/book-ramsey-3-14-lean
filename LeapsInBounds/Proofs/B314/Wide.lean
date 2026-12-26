module
public import LeapsInBounds.Proofs.B314.Tight

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search.Wide

def fits (i r f : Nat) (c : Col) : Bool :=
  if c.2 &&& i == 0 then
    17 ≤ wt c.2 + wt (cut r c.2) + min (12 - wt r) (wt (cut f c.2))
  else wt (r &&& c.2) ≤ 2

def fill (s : Board) (i : Nat) : Board → Nat → Nat → List Board
  | [],r,f =>
    next s i (([9,10,11,12].flatMap (quota s f r allBits)).map (r ||| ·))
  | c::cs,r,f =>
    if 12 < wt r || wt r + wt f < 9 then [] else
    let a := f &&& c.2
    let top := 2 - wt (r &&& c.2)
    if c.2 &&& i == 0 || wt a ≤ top then fill s i cs r f else
    if !(s.all (fits i r f)) then [] else
    let d := cut f c.2
    (List.range (top+1)).flatMap fun k =>
      if wt r + k + wt d < 9 then [] else
      (choose (s.map Prod.snd) a k).flatMap fun x => fill s i cs (r ||| x) d
