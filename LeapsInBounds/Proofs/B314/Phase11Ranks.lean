module
public import LeapsInBounds.Proofs.B314.WheelRows
public import LeapsInBounds.Proofs.B314.E14
public import LeapsInBounds.Proofs.B314.RootCases

public section
namespace LeapsInBounds.Proofs.B314.Search.Phase11
open Triangle Base
theorem rank11 : solved 11 := solved_of_dead
  (rewind c0 (rewind c1 (rewind c2 (rewind c3 (rewind c4
  (rewind c5 (rewind c6 (rewind c7 (rewind c8 (rewind c9
  (rewind c10 (rewind c11 (rewind c12 (rewind c13 (done c14)))))))))))))))


theorem excluded_of_solved {i:ℕ} (e:solved i):Excluded i:=by
  rintro A h nt ⟨a,b,c,x,y,z⟩ m l rfl
  obtain ⟨p,v⟩:=init h m.1.1 (listed l)
  exact e ⟨A,_,p,[a,b,c,x,y,z],h,nt,m,l,rfl,v⟩

theorem seven : Prior:=by
  intro i hi
  simp only [prior,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded_of_solved first
  · exact excluded_of_solved second
  · exact excluded_of_solved sixth
  · exact excluded_of_solved rank6
  · exact excluded_of_solved rank8
  · exact excluded_of_solved rank11
  exact excluded_of_solved rank15

theorem rest (replay:∀ i < 36, i≠0→i≠1→i≠5→i≠6→i≠8→i≠15→i≠11→solved i) : Remaining:=by
  intro i hi ni
  simp only [prior,List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
  obtain ⟨a,b,c,d,e,f,g⟩:=ni
  exact excluded_of_solved (replay i hi a b c d e g f)
