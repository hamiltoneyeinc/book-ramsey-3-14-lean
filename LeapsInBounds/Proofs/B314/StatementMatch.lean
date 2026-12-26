module
public import LeapsInBounds.Statements.BookRamsey

@[expose] public section
namespace LeapsInBounds.Proofs.B314.StatementMatch

def statementMatch (m n size : Nat) : Prop :=
  LeapsInBounds.BookRamsey.UpperBound m n size ↔
    ∀ G : SimpleGraph (Fin 32),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 3 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 14 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w)

theorem statement :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32 ↔
    ∀ G : SimpleGraph (Fin 32),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 3 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 14 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Iff.rfl
