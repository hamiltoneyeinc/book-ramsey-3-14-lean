module
public import LeapsInBounds.Proofs.B314.EightCover

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem tightCover {N R B m a d : Finset V} {need cost : ℕ}
    (hb : B ⊆ univ \ N)
    (low : need ≤ (N \ m).card)
    (pay : ((N \ R) ∩ a).card + ((N \ R) ∩ d).card ≤ cost) :
    let can := univ \ (R ∪ B)
    let f := can \ (m ∪ a)
    let k := (R \ m).card + f.card + cost
    need ≤ k ∧ (k = need → f ⊆ N ∧ can ∩ ((m ∩ a) ∪ d) ⊆ univ \ N) := by
  intro can f k
  let X := N \ R
  have sub : N \ m ⊆ ((R \ m) ∪ (f ∩ N)) ∪ ((X ∩ a) \ m) := by
    intro z hz
    obtain ⟨n,t⟩ := mem_sdiff.mp hz
    by_cases r : z ∈ R
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨r,t⟩))
    have b : z ∉ B := fun h => (mem_sdiff.mp (hb h)).2 n
    by_cases q : z ∈ a
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨n,r⟩,q⟩,t⟩)
    exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨by simp [f,can,r,b,q,t],n⟩))
  have bound := low.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  have split := card_sdiff_add_card_inter (X ∩ a) m
  have sf := inter_subset_left (s₁:=f) (s₂:=N)
  have := card_le_card sf
  change (X ∩ a).card + (X ∩ d).card ≤ cost at pay
  unfold k
  refine ⟨by omega,fun eq => ⟨?_,?_⟩⟩
  · have hh := eq_of_subset_of_card_le sf (by omega)
    exact hh ▸ inter_subset_right
  have ma : (X ∩ a) ∩ m = ∅ := card_eq_zero.mp (by omega)
  have md : X ∩ d = ∅ := card_eq_zero.mp (by omega)
  intro z hz
  obtain ⟨j,hz⟩ := mem_inter.mp hz
  refine mem_sdiff.mpr ⟨mem_univ _,fun n => ?_⟩
  have x : z ∈ X := mem_sdiff.mpr ⟨n,fun r => (mem_sdiff.mp j).2 (mem_union_left _ r)⟩
  rcases mem_union.mp hz with q|q
  · obtain ⟨m',a'⟩ := mem_inter.mp q
    exact notMem_empty z (ma ▸ (show z ∈ (X ∩ a) ∩ m from mem_inter.mpr ⟨mem_inter.mpr ⟨x,a'⟩,m'⟩))
  exact notMem_empty z (md ▸ (show z ∈ X ∩ d from mem_inter.mpr ⟨x,q⟩))

variable {A : M} {g : Board} {e : Index} {i : ℕ} (h : Avoid A)
include h
theorem boundOK (v : Valid e A g) (hi : i < 32)
    {R m : Finset V} {need : ℕ} {c : Cover}
    (r : g.R i = e.code R)
    (lo : need ≤ (redNeighbors A (e.pt i) \ m).card)
    (p : Paid e (redNeighbors A (e.pt i) \ R) c) :
    ∃ b, boundRow g i (e.code m) need c = some b ∧ Valid e A b := by
  obtain ⟨B,hb,q⟩ := v.2 i hi
  obtain ⟨ok,a,d,ha,hd,pay⟩ := p
  obtain ⟨lb,eq⟩ := tightCover hb lo pay
  simp only [boundRow,ok,r,q,ha,hd,←e.whole,e.union,e.inter,e.diff,e.size,
    Bool.false_or,decide_eq_true_eq,not_lt.mpr lb,ite_false,beq_iff_eq]
  split
  next b => exact ⟨_,rfl,Valid.add h v hi (eq b).1 (eq b).2⟩
  exact ⟨_,rfl,v⟩

theorem stepOK (v : Valid e A g) (hi : i < 32) (j z : ℕ) :
    ∃ b, stepRow g i j z = some b ∧ Valid e A b := by
  obtain ⟨R,sub,r⟩ := v.1 i hi
  rw [stepRow]
  split
  · obtain ⟨m,eq,lo⟩ := demandOK h v hi j
    dsimp only
    rw [eq,r]
    exact boundOK h v hi r lo (coverOK h v sub _ _)
  dsimp only
  split
  next b =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨hj,big⟩ := b
    obtain ⟨T,ht,t⟩ := v.1 _ hj
    rw [r,t,e.inter,e.size] at big
    have ne : A (e.pt i) (e.pt (j-34)) ≠ 1 := fun q =>
      (not_lt.mpr ((card_le_card (inter_subset_inter sub ht)).trans (redCount h q))) big
    have no : e.pt (j-34) ∉ R := fun a => ne (mem_redNeighbors.mp (sub a))
    rw [r,ite_eq_right (fun a => no ((e.hit _ hj).mp a)),←e.one hj,←e.zero]
    exact ⟨_,rfl,Valid.add h v hi (empty_subset _) (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_univ _,fun a => ne (mem_redNeighbors.mp a)⟩))⟩
  exact ⟨_,rfl,v⟩

theorem refuteOK (v : Valid e A g) (n t : ℕ) : refute n g t = false := by
  induction n generalizing g t with
  | zero => rfl
  | succ n ih =>
    rw [refute]
    split
    · rfl
    obtain ⟨b,eq,ok⟩ := stepOK h v (Nat.mod_lt t (by decide : 0 < 32))
      (t/32%128) (t/4096%16777216)
    rw [eq]
    exact ih ok _
