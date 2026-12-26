module
public import LeapsInBounds.Proofs.B314.Terms9Blue2
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Bridge9Q0end (i:ℕ) (l:2≤ i) (u:i<4) : Bridge9Q0fn i=groupAt Bridge9Q0vals i := by
  interval_cases i <;> decide +kernel
theorem Bridge9Q0_ok {A:M} {S:Finset V} (h:Avoid A) :
    Bounded (F A S 6 R6) (groupSum Bridge9Q0vals) (-bill2 A S rate9 0) := by
  rw [←sum_eq Bridge9Q0start Bridge9Q0end]
  exact pair_packet h Rstage2 Rstage3 Rstage4 Rstage5 (i:=0) (by decide) 0
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) rate9 Bridge9Q0list
