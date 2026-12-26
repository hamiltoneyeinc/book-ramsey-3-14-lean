module
public import LeapsInBounds.Proofs.B314.WideRun
public import LeapsInBounds.Proofs.B314.TightProof
import all LeapsInBounds.Proofs.B314.TightProof

public section
namespace LeapsInBounds.Proofs.B314.Search.Wide
open Finset Base Triangle Triangle.Star
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {A : M} {p : Label} {l : List V} {s : Board} {g : Eight.Board}
  {x a : V} {n k d : ℕ} {ts : List Board} (h : Avoid A)

include h
theorem chooseOK (ord : Prefix A p l x) (F : Finset V)
    (fr : ∀ i ∈ F, i ∉ insert x l.toFinset) :
    bits p (F ∩ redNeighbors A x) ∈
      choose ((board A p l).map Prod.snd) (bits p F) (F ∩ redNeighbors A x).card := by
  let T := F ∩ redNeighbors A x
  have sub : slots p T ⊆ slots p F := fun _ e => atSlot.mpr (mem_inter.mp (atSlot.mp e)).1
  have ok : Ordered (l.map fun a => slots p (redNeighbors A a)) (slots p F) (slots p T) := by
    intro i ei j ej ij same
    have a := atSlot.mp ei
    obtain ⟨b,r⟩ := mem_inter.mp (atSlot.mp ej)
    have eq (k : V) (hk : k ∈ l) : A k (p i) = A k (p j) := by
      have e := same _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      rw [atSlot,atSlot,mem_redNeighbors,mem_redNeighbors] at e
      have := h.binary k (p i)
      have := h.binary k (p j)
      omega
    exact atSlot.mpr (mem_inter.mpr ⟨a,mem_redNeighbors.mpr
      (ord i j (fr _ a) (fr _ b) ij eq (mem_redNeighbors.mp r))⟩)
  have m := choices _ sub ok
  rw [show (slots p T).card = T.card from card_map _] at m
  simpa only [bits,board,entry,List.map_map,Function.comp_def,T] using m

theorem fitsOK {R F : Finset V} (fr : x ∉ l) (r : R ⊆ redNeighbors A x)
    (lo : redNeighbors A x \ R ⊆ F) (p : Label) :
    (board A p l).all (fits (bits p {x}) (bits p R) (bits p F)) := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hc
  simp only [fits,entry,beq_iff_eq,test,mem_redNeighbors]
  simp only [bitsCut,bitsMeet,bitsWt]
  split
  next v =>
    let X := redNeighbors A x
    let C := redNeighbors A a
    have ne : x ≠ a := fun e => fr (e.symm ▸ m)
    have blue := Eight.blueCount h ne (rev h ((h.binary a x).resolve_right v))
    have cover : X ∪ C ⊆ C ∪ (R \ C) ∪ ((X \ R) \ C) := by
      intro i
      simp only [mem_union,mem_sdiff]
      tauto
    have b := blue.trans ((card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
    have q : (X \ R) \ C ⊆ F \ C := fun _ e =>
      mem_sdiff.mpr ⟨lo (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
    have t : (X \ R) \ C ⊆ X \ R := sdiff_subset
    have y := card_le_card t
    rw [card_sdiff_of_subset r] at y
    have := card_le_card q
    have := (ranges h).high x
    have := card_redNeighbors h x
    unfold X C at *
    exact decide_eq_true (by omega)
  next v =>
    exact decide_eq_true ((card_le_card (inter_subset_inter r (Subset.refl _))).trans
      (Eight.redCount h (rev h (not_not.mp v))))

theorem fillOK (ord : Prefix A p l x) (fr : x ∉ l) (cs : Board)
    (sub : ∀ c ∈ cs, c ∈ board A p l) {R F : Finset V}
    (r : R ⊆ redNeighbors A x) (lo : redNeighbors A x \ R ⊆ F)
    (fresh : ∀ i ∈ F, i ∉ insert x l.toFinset) (dis : Disjoint F R) :
    board A p (x::l) ∈ fill (board A p l) (bits p {x}) cs (bits p R) (bits p F) := by
  have low : 9 ≤ (redNeighbors A x).card := by
    have := card_redNeighbors h x
    have := (ranges h).low x
    omega
  have high : (redNeighbors A x).card ≤ 12 := by
    have := card_redNeighbors h x
    have := (ranges h).high x
    omega
  induction cs generalizing R F with
  | nil =>
    rw [fill]
    apply child h fr
    have eq : F ∩ redNeighbors A x = redNeighbors A x \ R := by
      exact Subset.antisymm (fun _ m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        disjoint_left.mp dis (mem_inter.mp m).1⟩)
        (fun _ m => mem_inter.mpr ⟨lo m,(mem_sdiff.mp m).1⟩)
    have m := chooseOK h ord F fresh
    rw [eq,card_sdiff_of_subset r] at m
    refine List.mem_map.mpr ⟨bits p (redNeighbors A x \ R),
      List.mem_flatMap.mpr ⟨(redNeighbors A x).card,?_,?_⟩,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil]
      omega
    · rw [quota,everything p,bitsMeet,bitsMeet,bitsWt,univ_inter,univ_inter,
        ite_eq_left (card_le_card r)]
      exact m
    rw [bitsUnion,union_sdiff_of_subset r]
  | cons c cs ih =>
    have tail : ∀ a ∈ cs, a ∈ board A p l := fun a m => sub a (List.mem_cons_of_mem _ m)
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (sub c List.mem_cons_self)
    have rh := (card_le_card r).trans high
    have rf : 9 ≤ R.card + F.card := by
      have := card_le_card lo
      rw [card_sdiff_of_subset r] at this
      omega
    rw [fill]
    simp only [bitsWt,decide_eq_false (not_lt.mpr rh),decide_eq_false (not_lt.mpr rf),
      Bool.or_self,Bool.false_eq_true,ite_false]
    split
    · exact ih tail r lo fresh dis
    next t =>
      rw [fitsOK h fr r lo p]
      simp only [Bool.not_true,Bool.false_eq_true,ite_false,entry,bitsMeet,bitsCut,bitsWt]
      have red : A a x = 1 := by
        simp only [Bool.or_eq_true,not_or,entry,beq_iff_eq,test,mem_redNeighbors,not_not] at t
        exact t.1
      let C := redNeighbors A a
      let E := (F ∩ C) ∩ redNeighbors A x
      have er : E ⊆ redNeighbors A x := inter_subset_right
      have ef : E ⊆ F := inter_subset_left.trans inter_subset_left
      have ec : E ⊆ C := inter_subset_left.trans inter_subset_right
      have de : Disjoint R E := (dis.mono_left ef).symm
      have cost : E.card ≤ 2 - (R ∩ C).card := by
        have d : Disjoint (R ∩ C) E := de.mono_left inter_subset_left
        have z : (R ∩ C) ∪ E ⊆ redNeighbors A x ∩ C :=
          union_subset (inter_subset_inter r (Subset.refl _)) (subset_inter er ec)
        have y := (card_le_card z).trans (Eight.redCount h (rev h red))
        rw [card_union_of_disjoint d] at y
        omega
      have lo' : redNeighbors A x \ (R ∪ E) ⊆ F \ C := by
        intro i m
        obtain ⟨a,b⟩ := mem_sdiff.mp m
        have u := lo (mem_sdiff.mpr ⟨a,fun e => b (mem_union_left _ e)⟩)
        exact mem_sdiff.mpr ⟨u,fun e => b (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨u,e⟩,a⟩))⟩
      have rem : 9 ≤ R.card + E.card + (F \ C).card := by
        have z := card_le_card lo'
        rw [card_sdiff_of_subset (union_subset r er),card_union_of_disjoint de] at z
        omega
      refine List.mem_flatMap.mpr ⟨E.card,List.mem_range.mpr (Nat.lt_succ_of_le cost),?_⟩
      rw [ite_eq_right (not_lt.mpr rem)]
      refine List.mem_flatMap.mpr ⟨_,chooseOK h ord (F ∩ C) (fun _ m => fresh _ (mem_inter.mp m).1),?_⟩
      rw [bitsUnion]
      apply ih tail (union_subset r er) lo' (fun _ m => fresh _ (mem_sdiff.mp m).1)
      exact disjoint_union_right.mpr ⟨dis.mono_left sdiff_subset,
        disjoint_left.mpr fun _ m e => (mem_sdiff.mp m).2 (ec e)⟩

omit h in
theorem orderOK (s : Board) (m : ℕ) : ∀ a ∈ order s m, a ∈ s := by
  have put (c : Col) (cs : Board) : ∀ a ∈ place m c cs, a ∈ c::cs := by
    induction cs with
    | nil => exact fun _ e => e
    | cons b cs ih =>
      rw [place]
      split
      · exact fun _ e => e
      intro a e
      rcases List.mem_cons.mp e with rfl|e
      · simp
      have := ih _ e
      simp only [List.mem_cons] at *
      tauto
  induction s with
  | nil => exact fun _ e => e
  | cons c cs ih =>
    intro a e
    rcases List.mem_cons.mp (put c (order cs m) a e) with rfl|e
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih _ e)

theorem ordinaryOK (v : Tight.Valid A l (board A p l) g) (j : ℕ) :
    ∃ q l', board A q l' ∈ ordinary (board A p l) g j := by
  unfold ordinary
  dsimp only
  split
  · exact ⟨_,_,List.mem_cons_self⟩
  next nz =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,not_or,not_not,not_le] at nz
    let x := p ⟨j,nz.1⟩
    have label : 64^j = bits p {x} := by simp [bits,slots,x,Packed.pack]
    have fresh := nz.2
    rw [label,fixed_eq,Nat.and_comm,test,List.mem_toFinset] at fresh
    obtain ⟨q,b,u,ord⟩ := relabel A p l x
    rw [label,b,u]
    obtain ⟨R,F,t⟩ := Tight.spaceOK h (v q b) l x
    rw [t.req,t.opt]
    exact ⟨q,x::l,fillOK h ord fresh _ (orderOK _ _) t.subset t.low t.fresh t.missing⟩

omit h
theorem stepOK (v : Live k s) (op z m d : ℕ) : ∃ t ∈ step k op z m d s, Live k t := by
  rw [step]
  split
  · obtain ⟨A,r,p,l,h,nt,best,hr,rfl,rfl⟩ := v
    have lim : Capped A (band (priority A r)).toNat := by
      intro t ht
      apply (best.1.2 t ht).trans
      rw [scoreBand hr (listed hr)]
      omega
    obtain ⟨g,e,w⟩ := Tight.computed h nt lim p l m d
    rw [e]
    obtain ⟨q,t,m⟩ := ordinaryOK h w (z-1)
    exact ⟨_,m,A,r,q,t,h,nt,best,hr,rfl,rfl⟩
  exact Tight.stepOK v _ _ _ _

theorem back (a : Dead k (advance k n d ts)) : Dead k ts := by
  induction n generalizing d ts with
  | zero => exact a
  | succ n ih =>
    cases ts with
    | nil => exact fun _ e => nomatch e
    | cons s ts =>
      rw [advance] at a
      dsimp only at a
      split at a <;> exact Sparse.unpush (ih a) (fun v => stepOK v _ _ _ _)

theorem undo {q : List Board} (e : advance k n d ts = q) (h : Dead k q) : Dead k ts :=
  back (n:=n) (d:=d) (by rwa [e])

theorem finish (e : advance k n d ts = []) : Dead k ts :=
  undo e (fun _ m => nomatch m)
