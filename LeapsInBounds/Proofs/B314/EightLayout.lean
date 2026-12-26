module
public import LeapsInBounds.Proofs.B314.EightPropagate

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def listing (p : V) (f : ℕ → V) (s l : List V) :=
  p :: ((List.range 8).map f ++ (s ++ l))

theorem indexed (t : List V) (len : t.length = 32) (full : t.toFinset = univ) :
    ∃ e : Index, e.l = t := by
  let g (i : V) := t[i.val]?.getD 0
  have sur : Function.Surjective g := by
    intro z
    have hz : z ∈ t := List.mem_toFinset.mp (by rw [full]; exact mem_univ _)
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hz
    refine ⟨⟨i,by omega⟩,?_⟩
    simp [g,List.getElem?_eq_getElem hi,eq]
  have inj := (Finite.injective_iff_surjective (f:=g)).mpr sur
  refine ⟨⟨t,len,full,List.nodup_iff_injective_get.mpr ?_⟩,rfl⟩
  intro i j eq
  have a : g ⟨i.val,by omega⟩ = g ⟨j.val,by omega⟩ := by
    simp only [g,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt,Option.getD_some]
    exact eq
  exact Fin.ext (congrArg (fun z : V => z.val) (inj a))

theorem appendMask (u : V → Bool) (a b : List V) :
    mask u (a ++ b) = mask u a + 64^a.length * mask u b := by
  induction a with
  | nil => simp [mask]
  | cons x a ih =>
    rw [List.cons_append,mask,mask,ih,List.length_cons,pow_succ]
    ring

theorem mapMask {f : ℕ → V} (t : List ℕ) (g : V → Bool) : mask g (t.map f) = mask (g ∘ f) t := by
  induction t <;> simp [mask, *]

theorem maskCongr {t : List ℕ} {u v : ℕ → Bool} (h : ∀ i ∈ t, u i = v i) :
    mask u t = mask v t := by
  induction t with
  | nil => rfl
  | cons i t ih => rw [mask,mask,h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

variable {A : M} {p u : V} {f : ℕ → V} {x : V → ℕ} {l s : List V} {e : Index}
  (h : Avoid A) (w : Profile A p f 8 x) (o : Order (blueNeighbors A p) l)
  (r : l.map x = a8) (os : SpareOrder A p f 8 s) (a : e.l = listing p f s l)

include os in
theorem spareMem (z : V) : z ∈ s ↔ z ∈ outside A p f 8 := by
  change z ∈ (s : Multiset V) ↔ z ∈ (outside A p f 8).val
  rw [os.1]

include h o os in
theorem makeIndex : ∃ e : Index, e.l = listing p f s l := by
  apply indexed
  · simp [listing,os.2,o.len]
  apply eq_univ_of_forall
  intro z
  simp only [List.mem_toFinset,listing,List.mem_cons,List.mem_append,List.mem_map,
    List.mem_range,spareMem os,o.mem]
  by_cases ne : z = p
  · exact .inl ne
  rcases h.binary p z with b|b
  · exact .inr (.inr (.inr (mem_blueNeighbors.mpr ⟨Ne.symm ne,b⟩)))
  by_cases m : z ∈ (range 8).image f
  · exact .inr (.inl (by simpa using m))
  exact .inr (.inr (.inl (mem_sdiff.mpr ⟨mem_redNeighbors.mpr b,m⟩)))

include a
theorem pointZero : e.pt 0 = p := by simp [Index.pt,a,listing]

theorem pointRim {i : ℕ} (hi : i < 8) : e.pt (i+1) = f i := by
  simp [Index.pt,a,listing,List.getElem?_append_left,hi]

include o r os in
theorem pointWord (hu : u ∈ blueNeighbors A p) {i : ℕ}
    (m : a8[i]? = some (x u)) (one : lone (x u)) : e.pt (13+i) = u := by
  rw [←r,List.getElem?_map] at m
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp m
  have yb : y ∈ blueNeighbors A p := (o.mem y).mp (List.mem_iff_getElem?.mpr ⟨_,hy⟩)
  obtain ⟨z,_,hz,uz⟩ := pick o r one
  have yu := (uz _ yb (eq.trans hz.symm)).trans (uz _ hu hz.symm).symm
  rw [Index.pt,a,listing,show 13+i=(12+i)+1 by omega,List.getElem?_cons_succ,
    List.getElem?_append_right (by simp;omega),List.length_map,List.length_range,
    show 12+i-8=4+i by omega,List.getElem?_append_right (by rw [os.2];omega),os.2,
    show 4+i-(12-8)=i by omega,hy,yu]
  rfl

include os in
theorem layoutCode (z : V) : e.code (redNeighbors A z) =
    (red A z p).toNat + 64 * mask (red A z) ((List.range 8).map f) +
      64^9 * adj A s z + 64^13 * adj A l z := by
  have eq : e.code (redNeighbors A z) = mask (red A z) e.l :=
    identical (by intro y _;apply Bool.eq_iff_iff.mpr;simp [red])
  rw [eq,a,listing,mask,appendMask,appendMask,List.length_map,List.length_range,os.2]
  unfold adj
  ring

include h w os in
theorem wordCode (hu : u ∈ blueNeighbors A p) :
    outsideRow (x u) (realRow A l s u) = e.code (redNeighbors A u) := by
  have eq : mask (red A u) ((List.range 8).map f) = expand (x u) := by
    rw [mapMask,expand]
    apply maskCongr
    intro i hi
    have v := val w hu (List.mem_range.mp hi)
    simp only [Function.comp_apply,red,h.symm u,←v,b]
    cases (x u).testBit i <;> decide
  rw [layoutCode os a,eq,show red A u p = false by simp [red,rev h (mem_blueNeighbors.mp hu).2]]
  simp [outsideRow,realRow]
