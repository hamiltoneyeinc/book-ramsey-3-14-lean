module
public import LeapsInBounds.Proofs.B314.ElevenProof
public import LeapsInBounds.Proofs.B314.Tip0
public import LeapsInBounds.Proofs.B314.Tip1
public import LeapsInBounds.Proofs.B314.Tip5
public import LeapsInBounds.Proofs.B314.Tip7
public import LeapsInBounds.Proofs.B314.Tip9
public import LeapsInBounds.Proofs.B314.Tip13
public import LeapsInBounds.Proofs.B314.Tip15
public import LeapsInBounds.Proofs.B314.Tip37
public import LeapsInBounds.Proofs.B314.Tip45
public import LeapsInBounds.Proofs.B314.Tip67
public import LeapsInBounds.Proofs.B314.Tip75
public import LeapsInBounds.Proofs.B314.Tip105
public import LeapsInBounds.Proofs.B314.Tip293
public import LeapsInBounds.Proofs.B314.Tip301

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 8192

open Finset Base
variable {A:M} {p:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 11 x)

theorem checked (d:ℕ) (m:d∈reps):∃ v, scan (casesOf d) v:=by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check0⟩
  · exact ⟨_,check1⟩
  · exact ⟨_,check3⟩
  · exact ⟨_,check5⟩
  · exact ⟨_,check7⟩
  · exact ⟨_,check9⟩
  · exact ⟨_,check11⟩
  · exact ⟨_,check13⟩
  · exact ⟨_,check15⟩
  · exact ⟨_,check33⟩
  · exact ⟨_,check37⟩
  · exact ⟨_,check41⟩
  · exact ⟨_,check45⟩
  · exact ⟨_,check67⟩
  · exact ⟨_,check73⟩
  · exact ⟨_,check75⟩
  · exact ⟨_,check105⟩
  · exact ⟨_,check293⟩
  · exact ⟨_,check301⟩

include w
theorem noEleven (h:Avoid A):False:=by
  obtain ⟨g,y,d,u,md,e⟩:=normalize w h
  obtain ⟨l,o,a⟩:=covered u e
  obtain ⟨v,c⟩:=checked d md
  generalize casesOf d=rs at c a
  induction rs generalizing v with
  | nil => contradiction
  | cons r rs ih =>
    rw [scan,Bool.and_eq_true] at c
    rcases List.mem_cons.mp a with eq|m
    · rw [←eq,sound h u o (I.filter v.testBit) 2 (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)] at c
      exact Bool.false_ne_true c.1
    exact ih _ c.2 m
