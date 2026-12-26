module
public import LeapsInBounds.Proofs.B314.EightIndex

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A : M} {g : Board} {e : Index} {i : ℕ} {u v : V} (h : Avoid A)

include h in
theorem redCount (r : A u v = 1) : (redNeighbors A u ∩ redNeighbors A v).card ≤ 2 := by
  rw [show redNeighbors A u ∩ redNeighbors A v = redCommon A u v by ext; simp]
  have := card_redCommon h u v
  have := h.red_cap u v r
  omega

include h in
theorem blueCount (ne : u ≠ v) (b : A u v = 0) : 17 ≤ (redNeighbors A u ∪ redNeighbors A v).card := by
  have q := card_union_add_card_inter (redNeighbors A u) (redNeighbors A v)
  rw [show redNeighbors A u ∩ redNeighbors A v = redCommon A u v by ext; simp] at q
  have := card_redCommon h u v
  have := card_redNeighbors h u
  have := card_redNeighbors h v
  have := blueBound h ne b
  omega

/-- The extra charge for multiple coverage counts a vertex once even
if it occurs in three or more of the selected neighbourhoods. -/
def Paid (e : Index) (x : Finset V) (c : Cover) :=
  c.clash = false ∧ ∃ a d, c.area = e.code a ∧ c.twice = e.code d ∧
    (x ∩ a).card + (x ∩ d).card ≤ c.cost

theorem paidNil (e : Index) (x : Finset V) : Paid e x ⟨0,0,0,false⟩ :=
  ⟨rfl,∅,∅,e.zero.symm,e.zero.symm,by simp⟩

theorem Paid.more {N R S : Finset V} {c : Cover} {k : ℕ}
    (p : Paid e (N \ R) c) (sub : R ⊆ N) (cap : (N ∩ S).card ≤ k) :
    Paid e (N \ R) (push c (e.code R) (e.code S) k) := by
  obtain ⟨ok,a,d,ha,hd,cost⟩ := p
  have sub' : R ∩ S ⊆ N ∩ S := inter_subset_inter sub (Subset.refl _)
  have lim := (card_le_card sub').trans cap
  simp only [push,ok,ha,hd,e.inter,e.size,e.union,decide_eq_false (not_lt.mpr lim),Bool.or_self]
  refine ⟨rfl,_,_,rfl,rfl,?_⟩
  let X := N \ R
  change (X ∩ (a ∪ S)).card + (X ∩ (d ∪ (a ∩ S))).card ≤ c.cost + (k - (R ∩ S).card)
  have eq : X ∩ S = (N ∩ S) \ (R ∩ S) := by ext; simp [X]; tauto
  have sm := card_sdiff_of_subset sub'
  rw [←eq] at sm
  have ab := card_union_add_card_inter (X ∩ a) (X ∩ S)
  have bc := card_union_le (X ∩ d) ((X ∩ a) ∩ (X ∩ S))
  rw [show X ∩ (a ∪ S) = (X ∩ a) ∪ (X ∩ S) by ext; simp; tauto,
    show X ∩ (d ∪ (a ∩ S)) = (X ∩ d) ∪ ((X ∩ a) ∩ (X ∩ S)) by ext; simp; tauto]
  change (X ∩ a).card + (X ∩ d).card ≤ _ at cost
  omega

include h

theorem coverOK (v : Valid e A g) {R : Finset V} (sub : R ⊆ redNeighbors A u)
    (n z : ℕ) : Paid e (redNeighbors A u \ R) (cover g (e.code R) n z) := by
  induction n generalizing z with
  | zero => exact paidNil _ _
  | succ n ih =>
    rw [cover]
    split
    · exact paidNil _ _
    dsimp only
    split
    · rw [←e.whole]
      apply (ih _).more sub
      rw [inter_univ]
      have := card_redNeighbors h u
      have := (ranges h).high u
      omega
    next small =>
      have lt := Nat.lt_of_not_ge small
      split
      next hit =>
        obtain ⟨s,hs,eq⟩ := v.1 _ lt
        rw [eq]
        apply (ih _).more sub
        exact (card_le_card (inter_subset_inter (Subset.refl _) hs)).trans
          (redCount h (mem_redNeighbors.mp (sub ((e.hit _ lt).mp hit))))
      exact ih _

theorem demandOK (v : Valid e A g) (hi : i < 32) (j : ℕ) :
    ∃ m, (demand g i j).1 = e.code m ∧
      (demand g i j).2 ≤ (redNeighbors A (e.pt i) \ m).card := by
  unfold demand
  split
  · refine ⟨∅,e.zero.symm,?_⟩
    simp only [sdiff_empty]
    have := card_redNeighbors h (e.pt i)
    have := (ranges h).low (e.pt i)
    omega
  split
  next b =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at b
    obtain ⟨⟨hj,ne⟩,hit⟩ := b
    obtain ⟨s,hs,eq⟩ := v.2 _ hj
    obtain ⟨t,ht,eq'⟩ := v.2 _ hi
    rw [eq'] at hit
    have non := (mem_sdiff.mp (ht ((e.hit _ hj).mp hit))).2
    have blue := blueCount h (fun a => ne ((e.unique hi hj).mp a))
      ((h.binary _ _).resolve_right (fun a => non (mem_redNeighbors.mpr a)))
    let m := univ \ s
    have le : redNeighbors A (e.pt j) ⊆ m := by
      intro z hz
      exact mem_sdiff.mpr ⟨mem_univ _,fun a => (mem_sdiff.mp (hs a)).2 hz⟩
    have sub : redNeighbors A (e.pt i) ∪ redNeighbors A (e.pt j) ⊆
        (redNeighbors A (e.pt i) \ m) ∪ m := by
      intro z hz
      rcases mem_union.mp hz with a|a
      · by_cases q : z ∈ m
        · exact mem_union_right _ q
        exact mem_union_left _ (mem_sdiff.mpr ⟨a,q⟩)
      exact mem_union_right _ (le a)
    have := blue.trans ((card_le_card sub).trans (card_union_le _ _))
    simp only [eq,←e.whole,e.diff,e.size]
    exact ⟨m,rfl,by change 17-m.card ≤ _; omega⟩
  exact ⟨univ,e.whole.symm,Nat.zero_le _⟩
