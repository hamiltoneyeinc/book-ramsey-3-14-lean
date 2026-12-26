module
public import LeapsInBounds.Proofs.B314.SearchGuide
public import LeapsInBounds.Proofs.B314.RankOne
public import LeapsInBounds.Proofs.B314.WheelEight
public import LeapsInBounds.Proofs.B314.WheelTwelve

public section
namespace LeapsInBounds.Proofs.B314.Search
open Triangle Finset Base
set_option maxHeartbeats 2400000

theorem second:solved 1:=solved_of_dead (rewind check1_0 (rewind check1_1 (rewind check1_2 (done check1_3))))

theorem first:solved 0:=solved_of_dead (done (n:=1) (d:=69) (by decide +kernel))
theorem sixth:solved 5:=solved_of_dead (done (n:=2) (d:=2370) (by decide +kernel))

abbrev WheelCases (extra:M→V→(ℕ→V)→ℕ→(V→ℕ)→Prop):Prop:=
    ∀ {A:M}, Avoid A→∀ {p f n x}, Profile A p f n x→Canonical A p n x→
      (n=8→Profile.Eight A p x ∧ Profile.Tight A p f)→
      (n=12→((blueNeighbors A p).filter (fun v => hits 12 (x v)=6)).card=1 ∧
        ∀ v∈blueNeighbors A p,hits 12 (x v)=5∨
          (hits 12 (x v)=6∧∀ i<12,bit (x v) i+bit (x v) ((i+1)%12)=1))→extra A p f n x→False

abbrev WheelExclusion:=WheelCases fun _ _ _ _ _ => True

theorem upper32_of_guided (wheel:WheelExclusion)
    (replay:∀ i < 36, i≠0→ i≠1→ i≠5→ solved i):
    LeapsInBounds.BookRamsey.UpperBound 3 14 32:= by
  apply upper32_of_triangles
  · intro A h p q y s
    obtain ⟨f,n,x,u,v⟩:=canonicalProfile h s
    refine wheel h u v ?_ ?_ trivial
    · rintro rfl
      exact ⟨u.eight,u.tight h⟩
    rintro rfl
    obtain ⟨a,b⟩:=u.twelveProfile h
    refine ⟨a,?_⟩
    intro z hz
    rcases b z hz with sz|sz
    · refine .inr ⟨sz,?_⟩
      intro i hi
      have l:=(u.realizes z hz).2
      have r:=l ((i+1)%12) (Nat.mod_lt _ (by decide))
      rw [u.arc.modEq] at r
      have:=(u.types h hz).2.2.2 sz i
      have:=l i hi
      omega
    exact .inl sz
  intro A h nt t mt
  obtain ⟨s,o,i,hi,v⟩:=censusCover h nt mt
  obtain ⟨r,m⟩:=selectRank mt (priority A)
  have l:=lt_of_le_of_lt (m.saturated (reorient h mt o).1 (priority_le hi v)
    ((reorient h mt o).2 r m.1.1)) hi
  have c:solved (priority A r):= by
    by_cases j:priority A r=0
    · exact j.symm ▸ first
    by_cases u:priority A r=1
    · exact u.symm ▸ second
    by_cases k:priority A r=5
    · exact k.symm ▸ sixth
    exact replay _ l j u k
  rcases r with ⟨a,b,c',x,y,z⟩
  obtain ⟨p,e⟩:=init h m.1.1 (listed l)
  exact c ⟨A,_,p,[a,b,c',x,y,z],h,nt,m,l,rfl,e⟩
