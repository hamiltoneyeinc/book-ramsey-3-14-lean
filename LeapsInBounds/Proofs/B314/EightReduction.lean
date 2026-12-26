module
public import LeapsInBounds.Proofs.B314.WheelCheck
public import LeapsInBounds.Proofs.B314.WheelTen
public import LeapsInBounds.Proofs.B314.WheelRecover
public import LeapsInBounds.Proofs.B314.Ring7
public import LeapsInBounds.Proofs.B314.NoEleven
public import LeapsInBounds.Proofs.B314.NineBranch

public section
namespace LeapsInBounds.Proofs.B314
open Triangle Base Finset Triangle.Profile.Ring12 Triangle.Star

private theorem allRows : RowCheck := List.all_eq_true.mp (show tailOK 0 = true from
  join r0 (join r1 (join r2 (join r3 (join r4 (join r5 (join r6 (join r7 rangeLast))))))))

theorem eight_of_spoke {A : M} (h : Avoid A) {p q y} (s : Spoke A p q y) :
    ∃ f x l, Profile A p f 8 x ∧ Order (blueNeighbors A p) l ∧ l.map x = Short.a8 := by
  obtain ⟨f,n,c⟩ := cycle h s
  obtain ⟨x,w⟩ := c.toProfile h
  have := w.len
  have := w.arc.len.2
  interval_cases n
  · exact Short.profiles8 h w
  all_goals exfalso
  · obtain ⟨_,_,_,u,o,r|r⟩ := Short.profiles9 h w
    · exact Nine.noA h u o r
    exact Nine.noB h u o r
  · exact w.noTen h
  · exact Eleven.noEleven w h
  exact impossible h w (List.all_eq_true.mp recovery) allRows
