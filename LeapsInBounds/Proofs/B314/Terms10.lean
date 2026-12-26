module
public import LeapsInBounds.Proofs.B314.Terms10Red2
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge10Q1end (i:ℕ) (l:2≤ i) (u:i<4) : Bridge10Q1fn i=groupAt Bridge10Q1vals i := by
  interval_cases i <;> decide +kernel
theorem Bridge10Q1_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) (groupSum Bridge10Q1vals) (-bill2 A S rate10 1) := by
  rw [←sum_eq Bridge10Q1start Bridge10Q1end]
  exact pair_packet h Rstage2 Rstage3 Rstage4 Rstage5 (i:=1) (by decide) 1
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) rate10 Bridge10Q1list
theorem Bridge10T_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) Bridge10T (-bill3 A S rate10) :=
  triangle_ok h _ (by decide +kernel)
