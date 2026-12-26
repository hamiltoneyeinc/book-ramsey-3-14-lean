module
public import LeapsInBounds.Proofs.B314.TightGrid

public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open Finset Base Triangle Triangle.Star Sparse
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A : M} {p : Label} {l : List V} {s : Board} {g : Eight.Board}
  {a b c x y z : V} {u : Page} {n : ℕ} (h : Avoid A)

/-- A propagated grid can force entries in addition to the complete columns.
The prefix order still holds on every subset of the remaining slots. -/
structure Space (A : M) (p : Label) (l : List V) (x : V) (g : Eight.Board)
    (R F : Finset V) : Prop where
  subset : R ⊆ redNeighbors A x
  known : l.toFinset ∩ redNeighbors A x ⊆ R
  low : redNeighbors A x \ R ⊆ F
  fresh : ∀ i ∈ F, i ∉ insert x l.toFinset
  missing : Disjoint F R
  req : yes (board A p l) g (bits p {x}) = bits p R
  opt : free (board A p l) g (bits p {x}) = bits p F

include h
theorem spaceOK (v : Eight.Valid (index p) A g) (l : List V) (x : V) :
    ∃ R F, Space A p l x g R F := by
  obtain ⟨r,hr,er⟩ := read v.1 x
  obtain ⟨b,hb,eb⟩ := read v.2 x
  obtain ⟨f,w,lo,hi⟩ := space h p l x
  refine ⟨(l.toFinset ∩ redNeighbors A x) ∪ r,f \ (r ∪ b),
    union_subset inter_subset_right hr,subset_union_left,?_,?_,?_,?_,?_⟩
  · intro i u
    obtain ⟨q,o⟩ := mem_sdiff.mp u
    refine mem_sdiff.mpr ⟨lo (mem_sdiff.mpr ⟨q,fun a => o (mem_union_left _ (mem_inter.mpr ⟨a,q⟩))⟩),?_⟩
    intro e
    rcases mem_union.mp e with e|e
    · exact o (mem_union_right _ e)
    exact (mem_sdiff.mp (hb e)).2 q
  · exact fun i e => hi i (mem_sdiff.mp e).1
  · apply disjoint_left.mpr
    intro i u e
    obtain ⟨q,o⟩ := mem_sdiff.mp u
    rcases mem_union.mp e with e|e
    · exact hi i q (mem_insert_of_mem (mem_inter.mp e).1)
    exact o (mem_union_left _ e)
  · rw [yes,known_eq h,er,bitsUnion]
  rw [free,w,er,eb,bitsUnion,bitsCut]

theorem member (ord : Prefix A p l x) {R F : Finset V} (t : Space A p l x g R F) (G : Finset V) :
    bits p (G ∩ (redNeighbors A x \ R)) ∈ quota (board A p l)
      (bits p F) (bits p R) (bits p G) (G ∩ redNeighbors A x).card := by
  let T := G ∩ (redNeighbors A x \ R)
  have sub : slots p T ⊆ slots p (G ∩ F) :=
    fun _ e => atSlot.mpr (inter_subset_inter (Subset.refl _) t.low (atSlot.mp e))
  have ok : Ordered (l.map fun a => slots p (redNeighbors A a)) (slots p (G ∩ F)) (slots p T) := by
    intro i ei j ej ij same
    obtain ⟨gi,fi⟩ := mem_inter.mp (atSlot.mp ei)
    have r := (mem_inter.mp (atSlot.mp ej)).2
    have eq (k : V) (hk : k ∈ l) : A k (p i) = A k (p j) := by
      have e := same _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      rw [atSlot,atSlot,mem_redNeighbors,mem_redNeighbors] at e
      have := h.binary k (p i)
      have := h.binary k (p j)
      omega
    exact atSlot.mpr (mem_inter.mpr ⟨gi,mem_sdiff.mpr ⟨mem_redNeighbors.mpr
      (ord i j (t.fresh _ fi) (t.fresh _ (t.low r)) ij eq (mem_redNeighbors.mp (mem_sdiff.mp r).1)),
      disjoint_left.mp t.missing fi⟩⟩)
  have m := choices _ sub ok
  have sm : (G ∩ R).card + T.card = (G ∩ redNeighbors A x).card := by
    have q := card_inter_add_card_sdiff (G ∩ redNeighbors A x) R
    rw [inter_assoc,inter_eq_right.mpr t.subset] at q
    simpa only [inter_sdiff_assoc,T] using q
  rw [quota,bitsMeet,bitsWt,bitsMeet,ite_eq_left (by omega),
    show (G ∩ redNeighbors A x).card - (G ∩ R).card = T.card by omega]
  rw [show (slots p T).card = T.card from card_map _] at m
  simpa only [bits,board,entry,List.map_map,Function.comp_def,T] using m

theorem domain (nt : ¬Tall A) (f : Face A a b c) (ex : Other A b c a x)
    (ey : Other A c a b y) (ez : Other A a b c z) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ord : Prefix A p l x) (v : Eight.Valid (index p) A g) (strict : Bool)
    (ok : strict → Cover.fee (Cover.mode A a b c x) ≤ 0) :
    bits p (redNeighbors A x) ∈ domains (board A p l) (free (board A p l) g (bits p {x}))
      (yes (board A p l) g (bits p {x})) (bits p (redNeighbors A a))
      (bits p (redNeighbors A b)) (bits p (redNeighbors A c)) strict := by
  obtain ⟨R,F,t⟩ := spaceOK h v l x
  rw [t.req,t.opt]
  let X := redNeighbors A x
  let Q := fun u => quota (board A p l) (bits p F) (bits p R) (bits p u)
  let P (k : ℕ×ℕ×ℕ×ℕ) :=
    (Q (single A a b c) k.1).flatMap fun i =>
    (Q (single A b c a) k.2.1).flatMap fun j =>
    (Q (single A c a b) k.2.2.1).flatMap fun m =>
    (Q (noneOf A a b c) k.2.2.2).map fun o => bits p R ||| i ||| j ||| m ||| o
  let d (u : Finset V) := (u ∩ X).card
  have mem : bits p X ∈ P (d (single A a b c),d (single A b c a),
      d (single A c a b),d (noneOf A a b c)) := by
    have pick := member h ord t
    refine List.mem_flatMap.mpr ⟨_,pick _,List.mem_flatMap.mpr ⟨_,pick _,
      List.mem_flatMap.mpr ⟨_,pick _,List.mem_map.mpr ⟨_,pick _,?_⟩⟩⟩⟩
    simp only [bitsUnion]
    congr 1
    ext i
    by_cases q : i ∈ R
    · have r := t.subset q
      simp [q,X,r]
    by_cases r : i ∈ redNeighbors A x
    · have nz : i ∉ l.toFinset := fun e => q (t.known (mem_inter.mpr ⟨e,r⟩))
      have m := freeGroup h f ex ey ez ha hb hc i (mem_sdiff.mpr ⟨r,nz⟩)
      simp [X,q,r]
      tauto
    simp [q,X,r]
  have e := (sizes h nt f ex ey ez).2
  change (d _,d _,d _,d _) ∈ _ at e
  simp only [domains,everything p,bitsUnion,bitsCut]
  split
  next v =>
    change bits p X ∈ P (3,1,1,4)
    have a1 := (sizes h nt f ex ey ez).1 (ok v)
    change d _ = 3 ∧ d _ = 1 ∧ d _ = 1 at a1
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
    rw [a1.1,a1.2.1,a1.2.2,show d (noneOf A a b c) = 4 by omega] at mem
    exact mem
  change bits p X ∈ P (2,1,1,5) ++ P (3,1,1,4) ++ P (2,1,1,4) ++ P (3,0,1,5) ++ P (3,1,0,5)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  simp only [List.mem_append]
  rcases e with q|q|q|q|q <;> rw [q] at mem <;> simp only [mem,or_true,true_or]
