module
public import LeapsInBounds.Proofs.B314.Tight
public import LeapsInBounds.Proofs.B314.SparseProof

public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open Finset Base Triangle Triangle.Star Sparse
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A : M} {p : Label} {l : List V} {s : Board} {g : Eight.Board}
  {x : V} {u : Page} {n z : ℕ}

theorem faceOK (e : face s z = some u) : u ∈ pages s := by
  simp only [face,bind,Option.bind_eq_some_iff] at e
  obtain ⟨a,ma,b,mb,c,mc,e⟩ := e
  split at e
  next ok =>
    cases e
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨da,ab⟩,ac⟩,ord⟩,bc⟩ := ok
    refine List.mem_flatMap.mpr ⟨a,List.mem_of_getElem? ma,?_⟩
    simp only [da,bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_of_getElem? mb,ab⟩,
      List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_of_getElem? mc,ac⟩,
        by simp [ord,bc]⟩,rfl⟩⟩
  contradiction

theorem slot_eq (p : Label) (x : V) : slot (bits p {x}) = (p.symm x).val := by
  rw [slot,show bits p {x} = 64^(p.symm x).val by simp [bits,slots,Packed.pack],
    show (64:ℕ)^(p.symm x).val = 2^(6*(p.symm x).val) by rw [pow_mul];rfl,Nat.log2_two_pow]
  omega

theorem read {f : ℕ → ℕ} {a : V → Finset V} (v : Eight.Good (index p) f a) (x : V) :
    ∃ r ⊆ a x, f (slot (bits p {x})) = bits p r := by
  have t := v _ (p.symm x).isLt
  simp only [point,Equiv.apply_symm_apply,sameCode] at t
  rwa [slot_eq]

variable (h : Avoid A) (nt : ¬Tall A) (lim : Capped A n)
include h nt lim

theorem markOK (v : Eight.Valid (index p) A g) (m : u ∈ pages (board A p l)) :
    ∃ b, mark n (board A p l) g u = some b ∧ Eight.Valid (index p) A b := by
  obtain ⟨a,_,b,_,c,_,f,rfl⟩ := page h m
  obtain ⟨x,ex,_,ix⟩ := locate (p:=p) h f
  obtain ⟨y,ey,_,iy⟩ := locate (p:=p) h (f.rotate h)
  obtain ⟨z,ez,_,iz⟩ := locate (p:=p) h ((f.rotate h).rotate h)
  obtain ⟨X,hx,lx⟩ := read v.1 x
  obtain ⟨Y,hy,ly⟩ := read v.1 y
  obtain ⟨Z,hz,lz⟩ := read v.1 z
  obtain ⟨B,hb,lb⟩ := read v.2 x
  have ub := bound h lim (show Layout A (a,b,c,x,y,z) from ⟨f,ex,ey,ez⟩)
  obtain ⟨d,hd,di⟩ := ban_ok hx hy hz ub p
  let D := ({y} ∪ {z} : Finset V) ∪ d
  have drop : D ⊆ univ \ redNeighbors A x := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun q => ?_⟩
    have xi := mem_redNeighbors.mp q
    rcases mem_union.mp hi with r|r
    · simp only [mem_union,mem_singleton] at r
      rcases r with rfl|rfl
      · have := (Cover.pair h f ex ey).1
        omega
      have := rev h (Cover.pair h ((f.rotate h).rotate h) ez ex).1
      omega
    exact disjoint_left.mp di q r
  have sub : redNeighbors A x ⊆ (univ \ B) \ D := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun b => (mem_sdiff.mp (hb b)).2 hi⟩,
      fun a => (mem_sdiff.mp (drop a)).2 hi⟩
  have clash : X ∩ D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (mem_sdiff.mp (drop (mem_inter.mp hi).2)).2 (hx (mem_inter.mp hi).1)
  have ok := locked (p:=p) (l:=l) h f ex ey ez
  obtain ⟨pass,U,hU,eq⟩ := pinned h nt f ex ey ez sub p _ ok
  have good := (monotone hx hy hz).trans ub
  unfold mark
  dsimp only
  rw [ix,iy,iz,lx,ly,lz,lb]
  simp only [entry,singleMask,hd,counted,bitsUnion,everything p,bitsMeet,bitsCut]
  change testSlots _ _ _ _ _ at pass
  unfold D at clash pass eq
  simp only [decide_eq_true good,clash,pass,eq,Bool.true_and]
  refine ⟨_,rfl,?_⟩
  rw [slot_eq,←sameCode,←sameCode]
  apply Eight.Valid.add h v (p.symm x).isLt
  · simpa only [point,Equiv.apply_symm_apply] using hU
  simpa only [point,Equiv.apply_symm_apply] using drop

theorem inferOK (v : Eight.Valid (index p) A g) (d : ℕ) :
    ∃ b, infer n (board A p l) g d = some b ∧ Eight.Valid (index p) A b := by
  unfold infer
  split
  · split
    · exact ⟨_,rfl,v⟩
    next e => exact markOK h nt lim v (faceOK e)
  exact Eight.stepOK h v (Nat.mod_lt d (by decide : 0 < 32)) _ _

theorem propagateOK (v : Eight.Valid (index p) A g) (m d : ℕ) :
    ∃ b, propagate n (board A p l) m d g = some b ∧ Eight.Valid (index p) A b := by
  induction m generalizing d g with
  | zero => exact ⟨_,rfl,v⟩
  | succ m ih =>
    obtain ⟨b,e,w⟩ := inferOK (l:=l) h nt lim v d
    rw [propagate,e]
    exact ih w _
