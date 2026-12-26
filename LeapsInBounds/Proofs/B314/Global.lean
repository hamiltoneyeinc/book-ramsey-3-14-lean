module
public import LeapsInBounds.Proofs.B314.GlobalPart8
public section
namespace LeapsInBounds.Proofs.B314.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open Finset Flags
theorem GlobalTo11 (i:ℕ) (u:i<11) : GlobalOK i := by
  by_cases a:i<8
  · exact GlobalTo8 i a
  have : 8≤ i := by omega
  interval_cases i <;> decide +kernel
theorem Globalabsurd {A:M} (h:Avoid A) (b:Within A univ GlobalBand) (g:376≤mass A)
    (ne:(univ:Finset V).Nonempty) : False :=
  conclude (checked plain_ok h b ⟨fun _ => g,by intro; contradiction⟩ GlobalTo11) (Fnn _ _ _ _) (by simp [F])
    (by decide) (Usample h ne) (by decide +kernel)
