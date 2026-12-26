module
public import LeapsInBounds.Proofs.B314.Search
public import LeapsInBounds.Proofs.B314.EightBoard

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search.Sparse
open Triangle.Star

def load : Board → Eight.Board
  | [] => Eight.blank
  | (i,x)::s => Eight.fixRow (load s) (i.log2 / 6) x

def row (s : Board) (j : Nat) :=
  let i := 64^j
  if 32 ≤ j || i &&& fixed s != 0 then [s] else
  let yes := known s i
  next s i (([9,10,11,12].flatMap (quota s (room s i) yes allBits)).map (yes ||| ·))

def advance (k : Nat) : Nat → Nat → List Board → List Board
  | 0,_,ts => ts
  | _+1,_,[] => []
  | n+1,d,s::ts =>
    let op := d%256
    let u := d/256
    if op < 192 then advance k n u (push (tick k op s) ts)
    else if op == 192 then
      let m := u%256
      if Eight.refute m (load s) (u/256) then advance k n (u >>> (8+36*m)) ts else s::ts
    else advance k n u (push (row s (op-193)) ts)
