module
public import LeapsInBounds.Proofs.B314.Terms9Red2
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge9Q1end (i:ℕ) (l:2≤ i) (u:i<4) : Bridge9Q1fn i=groupAt Bridge9Q1vals i := by
  interval_cases i <;> decide +kernel
theorem Bridge9Q1_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) (groupSum Bridge9Q1vals) (-bill2 A S rate9 1) := by
  rw [←sum_eq Bridge9Q1start Bridge9Q1end]
  exact pair_packet h Rstage2 Rstage3 Rstage4 Rstage5 (i:=1) (by decide) 1
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) rate9 Bridge9Q1list
theorem Bridge9T_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) Bridge9T (-bill3 A S rate9) :=
  triangle_ok h _ (by decide +kernel)
