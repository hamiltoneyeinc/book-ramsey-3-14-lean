module
public import LeapsInBounds.Proofs.B314.EightRim
public import LeapsInBounds.Proofs.B314.EightSweep
import all LeapsInBounds.Proofs.B314.EightSweep
import all LeapsInBounds.Proofs.B314.EightBoard
import all LeapsInBounds.Proofs.B314.EightFrame
import all LeapsInBounds.Proofs.B314.ShortEight
import all LeapsInBounds.Proofs.B314.Star

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- The third tip has four exterior choices and ten spare choices. -/
theorem listed204 {m q : ℕ} (a : (m,wt q) ∈ rows 8 a8 2 204)
    (b : q ∈ colours4) (lo : 1 ≤ wt q) (hi : wt q ≤ 2) :
    outsideRow 204 (m,q) ∈ choices := by
  have check : (rows 8 a8 2 204).all fun p => colours4.all fun t =>
      p.2 != wt t || wt t < 1 || 2 < wt t || decide (outsideRow 204 (p.1,t) ∈ choices) := by
    decide +kernel
  simpa [not_lt.mpr lo,not_lt.mpr hi] using
    List.all_eq_true.mp (List.all_eq_true.mp check _ a) _ b

theorem at204 {u : ℕ} (m : u ∈ choices) :
    atBit u 13 ∧ ¬ atBit u 14 ∧ ¬ atBit u 20 ∧ ¬ atBit u 28 := by
  have t : choices.all fun z => atBit z 13 && !atBit z 14 && !atBit z 20 && !atBit z 28 := by
    decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp t _ m

variable {A : M} {p : V} {f : ℕ → V} {x : V → ℕ} {l s : List V} {e : Index}
  (h : Avoid A)

include h
theorem fit204 {c d y z u : ℕ} (m : u ∈ choices)
    (a : outsideRow 51 (left,c) = e.code (redNeighbors A (e.pt 13)))
    (b : outsideRow 102 (right,d) = e.code (redNeighbors A (e.pt 14)))
    (q : y = e.code (redNeighbors A (e.pt 20))) (r : z = e.code (redNeighbors A (e.pt 28)))
    (v : u = e.code (redNeighbors A (e.pt 15))) : fits c d y z u := by
  obtain ⟨red,n,t,w⟩ := at204 m
  rw [v,e.hit _ (by decide : 13 < 32)] at red
  have blue (j : ℕ) (hj : j < 32) (ne : 15 ≠ j) (no : ¬atBit u j) :
      17 ≤ (redNeighbors A (e.pt 15) ∪ redNeighbors A (e.pt j)).card := by
    rw [v,e.hit _ hj] at no
    apply blueCount h (fun eq => ne ((e.unique (by decide) hj).mp eq))
    exact (h.binary _ _).resolve_right (fun k => no (mem_redNeighbors.mpr k))
  simp only [fits,a,b,q,r,v,e.union,e.inter,e.size,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨redCount h (mem_redNeighbors.mp red),blue _ (by decide) (by decide) n⟩,
    blue _ (by decide) (by decide) t⟩,blue _ (by decide) (by decide) w⟩

theorem tip204 (w : Profile A p f 8 x) (o : Order (blueNeighbors A p) l)
    (r : l.map x = a8) (os : SpareOrder A p f 8 s) (a : e.l = listing p f s l) :
    e.code (redNeighbors A (e.pt 15)) ∈ choices := by
  obtain ⟨u,hu,eq,_⟩ := pick o r (show lone 204 by decide +kernel)
  have mark' : mark 8 (x u) 2 := by rw [eq];decide
  obtain ⟨opt,hi,deg⟩ := options h w o r os (by decide : 2<8) mark' hu (by simp [eq])
  obtain ⟨t,t'⟩ := atMark h w hu (by decide : 2<8) mark'
  have := (w.tight h 2 _ hu t t').1
  have pt := pointWord o r os a hu (i:=2) (by rw [eq];rfl) (by rw [eq];decide +kernel)
  have z := wordCode h w os a hu
  rw [eq] at z opt
  rw [show (15:ℕ) = 13+2 from rfl,pt,←z]
  exact listed204 opt (tint4 os _) (by omega) hi
