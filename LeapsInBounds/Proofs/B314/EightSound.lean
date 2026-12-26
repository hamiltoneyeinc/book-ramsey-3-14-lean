module
public import LeapsInBounds.Proofs.B314.EightExtend

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A : M} {e : Index} (h : Avoid A)

include h

theorem retained {α : Type} {x : α} {xs : List α} {f : α → Board}
    (m : x ∈ xs) (v : Valid e A (f x)) (ts : List ℕ) : x ∈ retain f xs ts := by
  induction xs generalizing ts with
  | nil => contradiction
  | cons y ys ih =>
    cases ts with
    | nil => exact m
    | cons t ts =>
      rw [retain]
      rcases List.mem_cons.mp m with rfl|a
      · rw [refuteOK h v]
        exact List.mem_cons_self
      split
      · exact ih a ts
      exact List.mem_cons_of_mem _ (ih a ts)

theorem exclusion {c d x y : ℕ} (done : Complete c d)
    (base : Valid e A wheel)
    (a : outsideRow 51 (left,c) = e.code (redNeighbors A (e.pt 13)))
    (b : outsideRow 102 (right,d) = e.code (redNeighbors A (e.pt 14)))
    (mx : x ∈ initialX c d) (my : y ∈ initialY c d)
    (ex : x = e.code (redNeighbors A (e.pt 20))) (ey : y = e.code (redNeighbors A (e.pt 28)))
    (blue : A (e.pt 20) (e.pt 28) = 0)
    (m : e.code (redNeighbors A (e.pt 15)) ∈ choices) : False := by
  have v : Valid e A (tips c d) := Valid.fixed h (Valid.fixed h base (by decide : 13<32) a)
    (by decide : 14<32) b
  have vx := Valid.fixed h v (by decide : 20<32) ex
  have vy := Valid.fixed h v (by decide : 28<32) ey
  have vp : Valid e A (trial c d (x,y)) := Valid.fixed h vx (by decide : 28<32) ey
  have elig : 17 ≤ wt (x ||| y) := by
    rw [ex,ey,e.union,e.size]
    exact blueCount h (fun k => (by decide : (20:ℕ) ≠ 28)
      ((e.unique (by decide) (by decide)).mp k)) blue
  obtain ⟨xs,ys,rx,ry,eqx,eqy,cl⟩ := done
  have fx := retained h (f:=fixRow (tips c d) 20) mx vx rx
  have fy := retained h (f:=fixRow (tips c d) 28) my vy ry
  rw [←show narrow c d 20 = retain (fixRow (tips c d) 20) from rfl,eqx] at fx
  rw [←show narrow c d 28 = retain (fixRow (tips c d) 28) from rfl,eqy] at fy
  obtain ⟨us,mem,hx⟩ := List.mem_flatten.mp fx
  obtain ⟨p,q,end'⟩ := cl us mem
  have pair : (x,y) ∈ pairs us ys := List.mem_flatMap.mpr
    ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨fy,decide_eq_true elig⟩,rfl⟩⟩
  let u := e.code (redNeighbors A (e.pt 15))
  have mu : (x,y,u) ∈ second c d (retain (trial c d) (pairs us ys) p) :=
    List.mem_flatMap.mpr ⟨_,retained h pair vp p,List.mem_map.mpr
      ⟨u,List.mem_filter.mpr ⟨m,fit204 h m a b ex ey rfl⟩,rfl⟩⟩
  have vu : Valid e A (fresh c d (x,y,u)) := Valid.fixed h vp (by decide : 15<32) rfl
  have last := retained h mu vu q
  exact List.ne_nil_of_mem last (List.isEmpty_iff.mp end')

theorem eliminate {p a u z v : V} {f : ℕ → V} {x : V → ℕ} {l s : List V}
    (live : Live A p f x l s a u z v)
    (done : Complete (adj A s a) (adj A s u)) : False := by
  obtain ⟨⟨w,o,r,os,ha,hu,ea,eu,al,ur,_⟩,hz,hv,ez,ev,blue,mz,mv⟩ := live
  obtain ⟨e,layout⟩ := makeIndex h o os
  have coded {b : V} (hb : b ∈ blueNeighbors A p) {t i : ℕ}
      (et : x b = t) (m : a8[i]? = some t) (j : lone t) :
      outsideRow t (realRow A l s b) = e.code (redNeighbors A (e.pt (13+i))) := by
    subst t
    rw [pointWord o r os layout hb m j,wordCode h w os layout hb]
  have aa := coded ha ea (i:=0) rfl (by decide +kernel)
  have bb := coded hu eu (i:=1) rfl (by decide +kernel)
  simp only [realRow,al,ur] at aa bb
  have xy := coded hz ez (i:=7) rfl (by decide +kernel)
  have yy := coded hv ev (i:=15) rfl (by decide +kernel)
  refine exclusion h done (validWheel h w o r os layout) aa bb
    (List.mem_map.mpr ⟨_,mz,rfl⟩) (List.mem_map.mpr ⟨_,(List.mem_filter.mp mv).1,rfl⟩)
    xy yy ?_ (tip204 h w o r os layout)
  have pt := pointWord o r os layout hz (i:=7) (by rw [ez];rfl) (by rw [ez];decide +kernel)
  have qt := pointWord o r os layout hv (i:=15) (by rw [ev];rfl) (by rw [ev];decide +kernel)
  change A (e.pt (13+7)) (e.pt (13+15)) = 0
  rwa [pt,qt]
