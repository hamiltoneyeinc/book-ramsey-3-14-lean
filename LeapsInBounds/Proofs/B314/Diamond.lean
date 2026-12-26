module

public import LeapsInBounds.Proofs.B314.Bounds
public import LeapsInBounds.Proofs.B314.Faces

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Basic.Edge (refined miss miss_nn)

def Full (A : M) (a b : V) := A a b = 1 ∧ common A a b = 2

variable {A : M} (h : Avoid A) {a b x y : V}
include h

theorem twoPages (e : A a b = 1) (p : A a x = 1) (q : A b x = 1)
    (r : A a y = 1) (s : A b y = 1) (ne : x ≠ y) : Full A a b := by
  have sub : ({x,y} : Finset V) ⊆ redCommon A a b :=
    insert_subset (mem_redCommon.mpr ⟨p,q⟩) (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨r,s⟩))
  have u := card_le_card sub
  rw [card_pair ne] at u
  have := card_redCommon h a b
  have := h.red_cap a b e
  exact ⟨e,by omega⟩

theorem pagePair (e : Full A a b) :
    ∃ x y, x ≠ y ∧ A a x = 1 ∧ A b x = 1 ∧ A a y = 1 ∧ A b y = 1 := by
  have n := card_redCommon h a b
  have := e.2
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (redCommon A a b).card by omega)
  obtain ⟨y,q,ne⟩ := exists_mem_ne (show 1 < (redCommon A a b).card by omega) x
  exact ⟨x,y,ne.symm,(mem_redCommon.mp p).1,(mem_redCommon.mp p).2,mem_redCommon.mp q⟩

/-- At sum 22 the uncovered vertices, the page-pair deficit and the four
spoke deficits share a single unit. At sum 23 they all vanish. -/
theorem budget (e : Full A a b) (p : A a x = 1) (q : A b x = 1)
    (r : A a y = 1) (s : A b y = 1) (ne : x ≠ y) (bl : A x y = 0) :
    deg A a + deg A b + (∑ z, miss A a b x y z) + deficit 2 13 A x y +
      (2 - common A a x) + (2 - common A b x) +
      (2 - common A a y) + (2 - common A b y) ≤ 23 := by
  have := refined h e.1 p q r s ne bl
  have := e.2
  omega

theorem fullTriangle (e : Full A a b) (large : 22 ≤ deg A a + deg A b) :
    deg A a + deg A b ≤ 23 ∧ ∃ x, Full A a x ∧ Full A b x := by
  obtain ⟨x,y,ne,p,q,r,s⟩ := pagePair h e
  rcases h.binary x y with bl|red
  · have := budget h e p q r s ne bl
    have := sum_nonneg (s := univ) fun z => fun _ => miss_nn A a b x y z
    have := deficit_nonnegative h x y
    have := h.red_cap _ _ p
    have := h.red_cap _ _ q
    have := h.red_cap _ _ r
    have := h.red_cap _ _ s
    refine ⟨by omega,?_⟩
    by_cases t : common A a x = 2 ∧ common A b x = 2
    · exact ⟨x,⟨p,t.1⟩,⟨q,t.2⟩⟩
    exact ⟨y,⟨r,by omega⟩,⟨s,by omega⟩⟩
  have t := Basic.k4_deg h e.1 p r q s red
  norm_num at t
  have := (ranges h).low x
  have := (ranges h).low y
  exact ⟨by omega,x,twoPages h p e.1 (rev h q) r red (red_ne h s),
    twoPages h q (rev h e.1) (rev h p) s red (red_ne h r)⟩

end LeapsInBounds.Proofs.B314
