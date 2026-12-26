module

public import LeapsInBounds.Proofs.B314.ChartRows

@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

theorem late:levelCheck 5 2 R5 R6 Re5 40 42:= by decide +kernel
theorem Rstage1 {S:Finset V}:Stage S 1 R1 R2 Re1:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inr (by decide +kernel))
theorem Rstage2 {S:Finset V}:Stage S 2 R2 R3 Re2:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inr (by decide +kernel))
theorem Rstage3 {S:Finset V}:Stage S 3 R3 R4 Re3:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inr (by decide +kernel))
theorem Rstage4 {S:Finset V}:Stage S 4 R4 R5 Re4:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inr (by decide +kernel))
theorem Rgood5:valid 5 2 R5 R6 Re5:= by
  intro i hi j hj
  change i < 82 at hi
  by_cases a : i < 40
  · exact levelCheck_use early (by omega) (by omega) hj
  exact levelCheck_use late (by omega) (by omega) hj
theorem Rstage5 {S:Finset V}:Stage S 5 R5 R6 Re5:=
  stage_of_valid (by decide) (by decide) Rgood5 (.inr (by decide +kernel))
theorem Rsample {A : M} {S : Finset V} (h : Avoid A) (ne : (S : Finset V).Nonempty) :
    Occurs A S 6 R6 :=
  Rstage5.grow h (Rstage4.grow h (Rstage3.grow h (Rstage2.grow h (Rstage1.grow h (occurs_first h ne)))))
end LeapsInBounds.Proofs.B314.Sample
