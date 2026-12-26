module
public import LeapsInBounds.Proofs.B314.Deg13Part15
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem Deg13To17 (i:ℕ) (u:i<17) : Deg13OK i := by
  by_cases a:i<15
  · exact Deg13To15 i a
  have : 15≤ i := by omega
  interval_cases i <;> decide +kernel
theorem Deg13absurd {A:M} {S:Finset V} (h:Avoid A) (b:Within A S Deg13Band)
    (ne:(S:Finset V).Nonempty) : False :=
  conclude (checked marked_ok h b ⟨by intro; contradiction,by intro; contradiction⟩ Deg13To17) (Fnn _ _ _ _) (by simp [F])
    (by decide) (Rsample h ne) (by decide +kernel)
