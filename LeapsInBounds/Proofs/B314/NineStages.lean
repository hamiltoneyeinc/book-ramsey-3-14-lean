module
import all Mathlib.Data.List.Sort
public import LeapsInBounds.Proofs.B314.NineReady
public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Short
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem aChecked : (stages a9 aReady).all fun q =>
    decide (q.map Prod.fst).Nodup && branch a9 8 q := by decide +kernel
