module
public import LeapsInBounds.Proofs.B314.RankTable

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search.Phase11
open Triangle Base

def Excluded (i:ℕ) := ∀ {A:M}, Avoid A → ¬Tall A → ∀ {r},
  Ranked A (priority A) r → priority A r < 36 → priority A r=i → False

def prior:= [0,1,5,6,8,11,15]
abbrev Prior:=∀ i∈prior, Excluded i
abbrev Remaining:=∀ i<36, i∉prior → Excluded i
