module
public import LeapsInBounds.Proofs.B314.CoreEval

@[expose] public section
namespace LeapsInBounds.Proofs.B314.CoreEval

def expand32 (x : Nat) : Nat :=
  let x := (x ||| (x <<< 80)) &&& 0xffff00000000000000000000ffff
  let x := (x ||| (x <<< 40)) &&& 0xff0000000000ff0000000000ff0000000000ff
  let x := (x ||| (x <<< 20)) &&& 0xf00000f00000f00000f00000f00000f00000f00000f
  let x := (x ||| (x <<< 10)) &&& 0x3003003003003003003003003003003003003003003003
  let x := (x ||| (x <<< 5)) &&& 0x41041041041041041041041041041041041041041041041
  x

def col (row bits : Nat) (s : Board) : Board :=
  (64^row,expand32 bits)::s

def siblings (row : Nat) (s : Board) (rest : List Board) : Nat → Nat → List Board
  | 0,_ => rest
  | n+1,d => col row (d % 4294967296) s :: siblings row s rest n (d >>> 32)
