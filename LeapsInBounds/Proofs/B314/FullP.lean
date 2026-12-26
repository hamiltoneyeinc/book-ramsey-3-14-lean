module
public import LeapsInBounds.Proofs.B314.RevB.AttestedProbe
public import LeapsInBounds.Proofs.B314.RevP.Final0
public import LeapsInBounds.Proofs.B314.RevP.Final1
public import LeapsInBounds.Proofs.B314.RevP.Final3
public import LeapsInBounds.Proofs.B314.RevP.Final5
public import LeapsInBounds.Proofs.B314.RevP.Final6
public import LeapsInBounds.Proofs.B314.RevP.Final7
public import LeapsInBounds.Proofs.B314.RevP.Final10
public import LeapsInBounds.Proofs.B314.RevP.Final13
public import LeapsInBounds.Proofs.B314.RevP.Final15
public import LeapsInBounds.Proofs.B314.RevP.Final16
public import LeapsInBounds.Proofs.B314.RevP.Final19
public import LeapsInBounds.Proofs.B314.RevP.Final20
public import LeapsInBounds.Proofs.B314.RevP.Final21
public import LeapsInBounds.Proofs.B314.RevP.Final22
public import LeapsInBounds.Proofs.B314.RevP.Final23
public import LeapsInBounds.Proofs.B314.RevP.Final24
public import LeapsInBounds.Proofs.B314.RevP.Final25
public import LeapsInBounds.Proofs.B314.RevP.Final26
public import LeapsInBounds.Proofs.B314.RevP.Final28
public import LeapsInBounds.Proofs.B314.RevP.Final29
public import LeapsInBounds.Proofs.B314.RevP.Final30
public import LeapsInBounds.Proofs.B314.RevP.Final31
public import LeapsInBounds.Proofs.B314.RevP.Final32
public import LeapsInBounds.Proofs.B314.RevP.Final33
public import LeapsInBounds.Proofs.B314.RevP.Final34
public import LeapsInBounds.Proofs.B314.RevP.Final35

public section
namespace LeapsInBounds.Proofs.B314.Search
open Phase11
set_option maxHeartbeats 0

theorem upper32 : LeapsInBounds.BookRamsey.UpperBound 3 14 32 := by
  apply upper32_of_remaining26
  intro i hi hp a b c
  simp only [prior,List.mem_cons,List.not_mem_nil,or_false,not_or] at hp
  interval_cases i
  · omega
  · omega
  · omega
  · exact Tight.excluded10
  · exact Tight.excluded1
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Tight.excluded16
  · omega
  · exact Tight.excluded22
  · exact Tight.excluded21
  · exact Tight.excluded7
  · omega
  · exact Tight.excluded30
  · exact Tight.excluded5
  · exact Tight.excluded25
  · exact Tight.excluded20
  · exact Tight.excluded6
  · exact Wide.excluded15
  · exact Tight.excluded29
  · exact Tight.excluded13
  · exact Tight.excluded19
  · exact Tight.excluded33
  · exact Wide.excluded3
  · exact Tight.excluded24
  · exact Tight.excluded26
  · exact Tight.excluded0
  · exact Tight.excluded32
  · exact Tight.excluded28
  · exact Tight.excluded34
  · exact Tight.excluded35
  · exact Tight.excluded23
  · exact Tight.excluded31

theorem upper32_mathlib :
    ∀ G : SimpleGraph (Fin 32),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 3 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 14 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  statement.mp upper32
