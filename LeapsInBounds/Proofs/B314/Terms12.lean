module
public import LeapsInBounds.Proofs.B314.Terms12Red2
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge12Q1end (i:ℕ) (l:2≤ i) (u:i<4) : Bridge12Q1fn i=groupAt Bridge12Q1vals i := by
  interval_cases i <;> decide +kernel
theorem Bridge12Q1_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) (groupSum Bridge12Q1vals) (-bill2 A S rate12 1) := by
  rw [←sum_eq Bridge12Q1start Bridge12Q1end]
  exact pair_packet h Rstage2 Rstage3 Rstage4 Rstage5 (i:=1) (by decide) 1
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) rate12 Bridge12Q1list
theorem Bridge12T_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) Bridge12T (-bill3 A S rate12) :=
  triangle_ok h _ (by decide +kernel)
