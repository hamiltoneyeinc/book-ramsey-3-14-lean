module
public import LeapsInBounds.Proofs.B314.NineSearch
import all LeapsInBounds.Proofs.B314.NineSearch
import all LeapsInBounds.Proofs.B314.ShortEight
import all LeapsInBounds.Proofs.B314.Star
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Finset Base Short
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def bReady : List Group := eval% paint (reduce b9 (reduce b9 (base b9)))
theorem bReadyEq : paint (reduce b9 (reduce b9 (base b9)))=bReady:=by decide +kernel
