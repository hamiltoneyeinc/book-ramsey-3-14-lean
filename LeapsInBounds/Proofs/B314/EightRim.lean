module
public import LeapsInBounds.Proofs.B314.EightLayout

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A : M} {p : V} {f : ℕ → V} {x : V → ℕ} {l s : List V} {e : Index}
  (h : Avoid A) (w : Profile A p f 8 x) (o : Order (blueNeighbors A p) l)
  (r : l.map x = a8) (os : SpareOrder A p f 8 s) (a : e.l = listing p f s l)

include h w
theorem rimAdj (i : ℕ) {j : ℕ} (hj : j < 8) :
    A (f i) (f j) = 1 ↔ j = (i+7)%8 ∨ j = (i+1)%8 := by
  have st := w.arc.run (i+7)
  rw [show i+7+1 = i+8 by omega,w.arc.period,show i+7+2 = i+1+8 by omega,w.arc.period] at st
  constructor
  · intro red
    rcases onlyPages h st.1.pq st.1.py.1 st.1.qy.1 st.2.2.1 st.2.2.2 st.2.1
        (w.arc.run j).1.py.1 red with h|h
    · exact .inl (w.arc.distinct hj (Nat.mod_lt _ (by decide)) (h.trans (w.arc.modEq _).symm))
    exact .inr (w.arc.distinct hj (Nat.mod_lt _ (by decide)) (h.trans (w.arc.modEq _).symm))
  rintro (rfl|rfl) <;> rw [w.arc.modEq]
  · exact st.1.qy.1
  exact st.2.2.2

include o r os a
theorem codeRim {i : ℕ} (hi : i < 8) :
    rimRow i = e.code (redNeighbors A (e.pt (i+1))) := by
  have eq : mask (red A (f i)) ((List.range 8).map f) =
      mask (fun j => j == (i+7)%8 || j == (i+1)%8) (List.range 8) := by
    rw [mapMask]
    apply maskCongr
    intro j hj
    apply Bool.eq_iff_iff.mpr
    simp [red,rimAdj h w i (List.mem_range.mp hj)]
  have spare : adj A s (f i) = 0 := by
    apply empty
    intro z hz
    simp [red,(off h w ((spareMem os _).mp hz) i).2]
  have C := column w o hi
  rw [r] at C
  rw [pointRim a hi,layoutCode os a,eq,spare,←C,
    show red A (f i) p = true by simp [red,rev h (w.arc.run i).1.py.1]]
  simp [rimRow]

omit r in
theorem codePivot : 64*((64^12-1)/63) = e.code (redNeighbors A (e.pt 0)) := by
  have fixed (t : List V) (m : ∀ z ∈ t, A p z = 1) :
      mask (red A p) t = mask (fun _ => true) (List.replicate t.length (0:V)) := by
    induction t with
    | nil => rfl
    | cons z t ih =>
      rw [List.length_cons,List.replicate_succ,mask,mask,ih (fun y hy => m y (by simp [hy]))]
      simp [red,m z List.mem_cons_self]
  have rim (z) (hz : z ∈ (List.range 8).map f) : A p z = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact (w.arc.run i).1.py.1
  have ext : adj A l p = 0 := by
    apply empty
    intro z hz
    simp [red,(mem_blueNeighbors.mp ((o.mem _).mp hz)).2]
  rw [pointZero a,layoutCode os a,ext,adj,fixed _ rim,
    fixed s (fun z hz => mem_redNeighbors.mp (mem_sdiff.mp ((spareMem os _).mp hz)).1),
    List.length_map,List.length_range,os.2,show red A p p = false by simp [red,h.loopless]]
  decide +kernel

theorem validWheel : Valid e A wheel := by
  have go (t : List ℕ) (ok : ∀ i ∈ t, i < 8) (g : Board) (v : Valid e A g) :
      Valid e A (t.foldl (fun g i => fixRow g (i+1) (rimRow i)) g) := by
    induction t generalizing g with
    | nil => exact v
    | cons i t ih =>
      have hi := ok i List.mem_cons_self
      exact ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) _
        (Valid.fixed h v (by omega : i+1 < 32) (codeRim h w o r os a hi))
  exact go _ (fun _ hi => List.mem_range.mp hi) _
    (Valid.fixed h (validBlank h e) (by decide : 0 < 32) (codePivot h w o os a))
