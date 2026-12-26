module
public import LeapsInBounds.Proofs.B314.Terms10Blue2
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge10Q0end (i:ℕ) (l:2≤ i) (u:i<4) : Bridge10Q0fn i=groupAt Bridge10Q0vals i := by
  interval_cases i <;> decide +kernel
theorem Bridge10Q0_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) (groupSum Bridge10Q0vals) (-bill2 A S rate10 0) := by
  rw [←sum_eq Bridge10Q0start Bridge10Q0end]
  exact pair_packet h Rstage2 Rstage3 Rstage4 Rstage5 (i:=0) (by decide) 0
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) rate10 Bridge10Q0list
