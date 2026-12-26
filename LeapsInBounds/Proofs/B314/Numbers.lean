module
public import Mathlib.Tactic.Eval

@[expose] public section
namespace LeapsInBounds.Proofs.B314

/-- Most significant digit first. The alphabet starts at # and uses x in
place of the backslash. Only numeric inputs use this representation. -/
def number (s : String) : Nat :=
  s.toList.foldl (fun n c => n * 85 + (if c == 'x' then 57 else c.toNat - 35)) 0
