module
public import LeapsInBounds.Proofs.B314.EightBoard

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Index where
  l : List V
  len : l.length = 32
  full : l.toFinset = univ
  nodup : l.Nodup

namespace Index

def pt (e : Index) (i : ℕ) := e.l[i]?.getD 0
def code (e : Index) (s : Finset V) := mask (fun v => decide (v ∈ s)) e.l

variable (e : Index) (s t : Finset V) {i j : ℕ}

theorem readAt (hi : i < 32) : e.l[i]? = some (e.pt i) := by
  simp only [pt,List.getElem?_eq_getElem (show i < e.l.length by rw [e.len];exact hi),
    Option.getD_some]

theorem unique (hi : i < 32) (hj : j < 32) : e.pt i = e.pt j ↔ i = j := by
  constructor
  · intro h
    have q := (e.readAt hi).trans ((congrArg some h).trans (e.readAt hj).symm)
    rw [List.getElem?_eq_getElem (show i < e.l.length by rw [e.len];exact hi),
      List.getElem?_eq_getElem (show j < e.l.length by rw [e.len];exact hj)] at q
    exact e.nodup.getElem_inj_iff.mp (Option.some.inj q)
  exact fun h => h ▸ rfl

theorem size : wt (e.code s) = s.card := by
  have sm (l : List V) (hl : l.length ≤ 32) (u : V → Bool) :
      wt (mask u l) = (l.map fun z => (u z).toNat).sum ∧ wt (mask u l) ≤ l.length := by
    induction l with
    | nil => exact ⟨rfl,le_refl _⟩
    | cons a l ih =>
      simp only [List.length_cons] at hl ⊢
      obtain ⟨eq,h⟩ := ih (by omega)
      simp only [mask,List.map_cons,List.sum_cons,←eq,wt] at *
      cases u a <;> simp <;> omega
  rw [code,(sm e.l e.len.le _).1,←List.sum_toFinset _ e.nodup,e.full]
  simp [Bool.toNat]

theorem zero : e.code ∅ = 0 := empty (by simp)

theorem whole : e.code univ = allBits := by
  have const : (fun v : V => decide (v ∈ (univ : Finset V))) = fun _ => true := by funext; simp
  have eq (l : List V) :
      mask (fun _ => true) l = mask (fun _ => true) (List.replicate l.length (0:V)) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons,List.replicate_succ,mask,mask,ih]
  rw [code,const,eq,e.len]
  decide +kernel

theorem inter : e.code s &&& e.code t = e.code (s ∩ t) := by
  rw [code,code,meet,code]
  exact identical (by simp)

theorem union : e.code s ||| e.code t = e.code (s ∪ t) := by
  rw [code,code,join,code]
  exact identical (by simp)

theorem diff : cut (e.code s) (e.code t) = e.code (s \ t) := by
  rw [code,code,minus,code]
  exact identical (by simp)

theorem one (hi : i < 32) : e.code {e.pt i} = 64^i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [code,bitMask,show (64:ℕ)^i=2^(6*i) by rw [pow_mul];rfl,Nat.testBit_two_pow]
  by_cases hk : k%6=0
  · by_cases h : k/6 < 32
    · simp [hk,e.readAt h,e.unique h hi]
      omega
    rw [List.getElem?_eq_none (by rw [e.len];omega)]
    simp
    omega
  simp [hk]
  omega

theorem hit (hi : i < 32) : atBit (e.code s) i ↔ e.pt i ∈ s := by
  rw [atBit,←e.one hi,e.inter,bne_iff_ne]
  by_cases h : e.pt i ∈ s
  · have eq : s ∩ {e.pt i} = {e.pt i} := inter_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [eq,e.one hi]
    simp [h]
  rw [show s ∩ {e.pt i} = ∅ by ext; simp; grind,e.zero]
  simp [h]

end Index

def Good (e : Index) (g : ℕ → ℕ) (u : V → Finset V) :=
  ∀ i, i < 32 → ∃ s ⊆ u (e.pt i), g i = e.code s

def Valid (e : Index) (A : M) (g : Board) :=
  Good e g.R (redNeighbors A) ∧ Good e g.B (fun v => univ \ redNeighbors A v)

variable {e : Index} {A : M} {g : Board} {i : ℕ}

theorem Good.posted {u : V → Finset V} {f : ℕ → ℕ} (a : Good e f u)
    (sym : ∀ x y, x ∈ u y → y ∈ u x) (hi : i < 32) {s : Finset V} (hs : s ⊆ u (e.pt i)) :
    Good e (post f i (e.code s)) u := by
  intro j hj
  obtain ⟨t,ht,eq⟩ := a j hj
  rw [post,eq]
  split
  next v =>
    have := beq_iff_eq.mp v
    subst j
    exact ⟨_,union_subset ht hs,e.union _ _⟩
  split
  next v =>
    rw [←e.one hi]
    exact ⟨_,union_subset ht (singleton_subset_iff.mpr (sym _ _ (hs ((e.hit s hj).mp v)))),e.union _ _⟩
  exact ⟨_,ht,rfl⟩

variable (h : Avoid A)
include h

theorem Valid.add (v : Valid e A g) (hi : i < 32) {s t : Finset V}
    (hs : s ⊆ redNeighbors A (e.pt i)) (ht : t ⊆ univ \ redNeighbors A (e.pt i)) :
    Valid e A (stamp g i (e.code s) (e.code t)) := by
  exact ⟨v.1.posted (by intro x y; simp [h.symm y x]) hi hs,
    v.2.posted (by intro x y; simp [h.symm y x]) hi ht⟩

theorem Valid.fixed (v : Valid e A g) (hi : i < 32) {m : ℕ}
    (eq : m = e.code (redNeighbors A (e.pt i))) : Valid e A (fixRow g i m) := by
  rw [fixRow,eq,←e.whole,e.diff]
  exact Valid.add h v hi (Subset.refl _) (Subset.refl _)

theorem validBlank (e : Index) : Valid e A blank := by
  refine ⟨fun i _ => ⟨∅,empty_subset _,e.zero.symm⟩,fun i hi => ⟨{e.pt i},?_,(e.one hi).symm⟩⟩
  simp [h.loopless]
