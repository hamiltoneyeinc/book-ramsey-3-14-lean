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


def aReady : List Group := eval% paint (reduce a9 (reduce a9 (base a9)))
theorem aReadyEq : paint (reduce a9 (reduce a9 (base a9)))=aReady:=by decide +kernel
