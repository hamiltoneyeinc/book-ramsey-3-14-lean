module
public import LeapsInBounds.Proofs.B314.Wide

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search.Wide
open Triangle Triangle.Star

def place (mask : Nat) (c : Col) : Board → Board
  | [] => [c]
  | a::cs => if wt (a.2 &&& mask) ≤ wt (c.2 &&& mask) then c::a::cs
    else a::place mask c cs

def order (s : Board) (mask : Nat) := s.foldr (place mask) []

def ordinary (s : Board) (g : Eight.Board) (j : Nat) :=
  let i := 64^j
  if 32 ≤ j || i &&& fixed s != 0 then [s] else
  let r := Tight.yes s g i
  let f := Tight.free s g i
  fill s i (order s (r ||| f)) r f

def step (k op z m d : Nat) (s : Board) :=
  if op == 3 && z != 0 then
    match Tight.propagate (band k).toNat s m d (Sparse.load s) with
    | none => []
    | some g => ordinary s g (z-1)
  else Tight.step k op z m d s

def advance (k : Nat) : Nat → Nat → List Board → List Board
  | 0,_,ts => ts
  | _+1,_,[] => []
  | r+1,u,s::ts =>
    let op := u%4
    let z := u/4%32768
    if u%2 == 0 then advance k r (u >>> 17) (push (step k op z 0 0 s) ts)
    else
      let m := u/131072%256
      let d := u >>> 25
      advance k r (d >>> (36*m)) (push (step k op z m d s) ts)
