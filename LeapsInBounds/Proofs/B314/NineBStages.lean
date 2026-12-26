module
import all Mathlib.Data.List.Sort
public import LeapsInBounds.Proofs.B314.NineBReady
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Short
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bChecked : (stages b9 (swap bReady)).all fun q =>
    decide (q.map Prod.fst).Nodup && branch b9 8 q := by decide +kernel
