module
public import LeapsInBounds.Proofs.B314.RevB.Final2
public import LeapsInBounds.Proofs.B314.RevB.Final8
public import LeapsInBounds.Proofs.B314.RevB.Final17
public import LeapsInBounds.Proofs.B314.NoSpoke
public import LeapsInBounds.Proofs.B314.CensusCover

public section
namespace LeapsInBounds.Proofs.B314.Search
open Triangle Phase11

theorem upper32_of_remaining26
    (remaining : ∀ i < 36, i ∉ prior → i ≠ 7 → i ≠ 2 → i ≠ 9 → Excluded i) :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32 := by
  apply upper32_of_maximal_face
  intro A h nt t mt
  obtain ⟨s,o,i,hi,v⟩ := censusCover h nt mt
  obtain ⟨r,m⟩ := selectRank mt (priority A)
  have l := lt_of_le_of_lt (m.saturated (reorient h mt o).1 (priority_le hi v)
    ((reorient h mt o).2 r m.1.1)) hi
  by_cases e : priority A r ∈ prior
  · exact seven _ e h nt m l rfl
  by_cases a : priority A r = 7
  · exact Tight.excluded2 h nt m l a
  by_cases b : priority A r = 2
  · exact Wide.excluded8 h nt m l b
  by_cases c : priority A r = 9
  · exact Tight.excluded17 h nt m l c
  exact remaining _ l e a b c h nt m l rfl

theorem statement :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32 ↔
    ∀ G : SimpleGraph (Fin 32),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 3 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 14 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Iff.rfl
