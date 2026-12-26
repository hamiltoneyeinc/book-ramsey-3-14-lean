module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic

@[expose] public section
/- Matrix identities and graph reduction from BookRamseyWeighted. -/
namespace LeapsInBounds.Proofs.B314.Base

open scoped BigOperators

variable {N : ℕ}

def deg (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, A i j

def common (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  if i = j then 0 else 1 - A i j

/-- Unused pages of the ordered pair `(i, j)`: `r - common` on a red pair, `b - (blue common)` on a blue pair,
`0` on the diagonal. -/
def deficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  deg A i + deg A j - ((N : ℤ) - 2 - b) +
    A i j * (((N : ℤ) - 2 - b) + r - deg A i - deg A j) - common A i j +
    (if i = j then ((N : ℤ) - 2 - b) - deg A i else 0)

def rowDeficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, deficit r b A i j

/-- The deficit budget of a vertex of red degree `d`: the row deficits sum to `∑ i, beta N r b (deg A i)`. -/
def beta (N : ℕ) (r b d : ℤ) : ℤ :=
  (2 * (N : ℤ) + ((N : ℤ) - 2 - b) + r - 1) * d - ((N : ℤ) - 1) * ((N : ℤ) - 2 - b) - 3 * d ^ 2

/-- A symmetric loopless binary matrix whose two colours satisfy the page caps `r` (red) and `b` (blue). -/
structure Avoiding (r b : ℤ) (A : Fin N → Fin N → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  red_cap : ∀ i j, A i j = 1 → common A i j ≤ r
  blue_cap : ∀ i j, i ≠ j → A i j = 0 → common (blueAdj A) i j ≤ b

variable {r b : ℤ} {A : Fin N → Fin N → ℤ}

theorem red_ne (h : Avoiding r b A) {i j : Fin N} (hr : A i j = 1) : i ≠ j := by
  intro he
  subst j
  have hz := h.loopless i
  omega

theorem deg_nonneg (h : Avoiding r b A) (i : Fin N) : 0 ≤ deg A i :=
  Finset.sum_nonneg (fun j _ => by rcases h.binary i j with hb | hb <;> omega)

theorem deficit_diag (h : Avoiding r b A) (i : Fin N) : deficit r b A i i = 0 := by
  have hc : common A i i = deg A i := by
    unfold common deg
    apply Finset.sum_congr rfl
    intro k _
    rw [h.symm k i]
    rcases h.binary i k with hb | hb <;> simp [hb]
  unfold deficit
  rw [h.loopless i, hc, ite_eq_left rfl]
  ring

theorem red_common (h : Avoiding r b A) (i j : Fin N) (hr : A i j = 1) :
    common A i j = r - deficit r b A i j := by
  unfold deficit
  rw [hr, ite_eq_right (red_ne h hr)]
  ring

theorem blue_pair_red_common (r b : ℤ) (i j : Fin N) (hne : i ≠ j) (hb : A i j = 0) :
    common A i j = deg A i + deg A j - ((N : ℤ) - 2 - b) - deficit r b A i j := by
  unfold deficit
  rw [hb, ite_eq_right hne]
  ring

theorem blue_common_on_pair (h : Avoiding r b A) (i j : Fin N) (hne : i ≠ j) :
    common (blueAdj A) i j = (N : ℤ) - 2 - deg A i - deg A j + 2 * A i j + common A i j := by
  have hterm (k : Fin N) : blueAdj A i k * blueAdj A k j =
      1 - A i k - A j k + A i k * A k j -
        (if k = i then 1 - A i j else 0) - (if k = j then 1 - A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [blueAdj, hne, h.loopless, h.symm j i]
    · by_cases hj : k = j
      · subst k
        simp [blueAdj, hne, Ne.symm hne, h.loopless]
      · simp only [blueAdj, ite_eq_right (Ne.symm hi), ite_eq_right hj, ite_eq_right hi, h.symm k j]
        ring
  unfold common deg
  rw [show (∑ k, blueAdj A i k * blueAdj A k j) = _ from
    Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem deficit_nonnegative (h : Avoiding r b A) (i j : Fin N) : 0 ≤ deficit r b A i j := by
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hz | ho
    · have hcap := h.blue_cap i j he hz
      rw [blue_common_on_pair h i j he, hz, blue_pair_red_common r b i j he hz] at hcap
      linarith
    · have hcap := h.red_cap i j ho
      rw [red_common h i j ho] at hcap
      omega

theorem row_deficit_nonnegative (h : Avoiding r b A) (i : Fin N) : 0 ≤ rowDeficit r b A i :=
  Finset.sum_nonneg (fun j _ => deficit_nonnegative h i j)

theorem common_row_sum (A : Fin N → Fin N → ℤ) (i : Fin N) :
    (∑ j, common A i j) = ∑ k, A i k * deg A k := by
  unfold common deg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem deficit_row_sum (r b : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) :
    rowDeficit r b A i =
      ((N : ℤ) + ((N : ℤ) - 2 - b) + r - 1) * deg A i + (∑ j, deg A j) - ((N : ℤ) - 1) * ((N : ℤ) - 2 - b) -
      (deg A i) ^ 2 - 2 * (∑ j, A i j * deg A j) := by
  have hpoint (j : Fin N) : deficit r b A i j =
      (deg A i - ((N : ℤ) - 2 - b)) + deg A j + (((N : ℤ) - 2 - b) + r - deg A i) * A i j -
        A i j * deg A j - common A i j + (if i = j then ((N : ℤ) - 2 - b) - deg A i else 0) := by
    unfold deficit
    ring
  have hs : (∑ j, A i j) = deg A i := rfl
  have hc := common_row_sum A i
  unfold rowDeficit
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs, hc]
  ring

/-- The total vertex deficit is the ordered-pair budget. -/
theorem global_deficit_sum (r b : ℤ) (hs : ∀ i j, A i j = A j i) :
    (∑ i, rowDeficit r b A i) = ∑ i, beta N r b (deg A i) := by
  have hsw : (∑ i, ∑ j, A i j * deg A j) = ∑ j, (deg A j) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, pow_two]
    congr 1
    unfold deg
    exact Finset.sum_congr rfl (fun i _ => hs i j)
  rw [Finset.sum_congr rfl (fun i _ => deficit_row_sum r b A i)]
  unfold beta
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsw]
  ring

open LeapsInBounds.BookRamsey

/-- The integral adjacency matrix of a graph on `N` vertices. -/
noncomputable def graphMatrix (G : SimpleGraph (Fin N)) (i j : Fin N) : ℤ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem graphMatrix_one_iff (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

@[simp] theorem graphMatrix_zero_iff (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = 0 ↔ ¬G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

theorem graphMatrix_symm (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = graphMatrix G j i := by
  classical
  unfold graphMatrix
  by_cases ha : G.Adj i j
  · simp [ha, G.adj_symm ha]
  · have hnot : ¬ G.Adj j i := fun hh => ha (G.adj_symm hh)
    simp [ha, hnot]

theorem graphMatrix_compl (G : SimpleGraph (Fin N)) :
    blueAdj (graphMatrix G) = graphMatrix Gᶜ := by
  classical
  funext i j
  by_cases he : i = j
  · subst j
    simp [blueAdj, graphMatrix]
  · by_cases ha : G.Adj i j <;> simp [blueAdj, graphMatrix, he, ha, SimpleGraph.compl_adj]

theorem hasBook_of_common_ge {m : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) (ha : G.Adj i j)
    (hm : (m : ℤ) ≤ common (graphMatrix G) i j) : HasBook G m := by
  classical
  let pages := Finset.univ.filter (fun k : Fin N => G.Adj i k ∧ G.Adj j k)
  have hcount : common (graphMatrix G) i j = (pages.card : ℤ) := by
    unfold common
    calc
      (∑ k : Fin N, graphMatrix G i k * graphMatrix G k j) =
          ∑ k : Fin N, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have hs : G.Adj k j ↔ G.Adj j k := ⟨G.adj_symm, G.adj_symm⟩
        by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
          simp [graphMatrix, hi, hj, hs]
      _ = (pages.card : ℤ) := by
        rw [← Finset.sum_filter]
        simp [pages]
  rw [hcount] at hm
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ pages.card by exact_mod_cast hm)
  exact ⟨i, j, ha, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩

/-- A graph avoiding the two books yields a matrix satisfying the page caps. -/
theorem avoiding_graphMatrix {m n : ℕ} (hm : (m : ℤ) = r + 1) (hn : (n : ℤ) = b + 1)
    (G : SimpleGraph (Fin N)) (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) :
    Avoiding r b (graphMatrix G) := by
  refine ⟨graphMatrix_symm G, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    classical
    by_cases h : G.Adj i j <;> simp [graphMatrix, h]
  · intro i j he
    by_contra! hcount
    exact hr (hasBook_of_common_ge G i j ((graphMatrix_one_iff G i j).mp he) (by omega))
  · intro i j hne he
    by_contra! hcount
    rw [graphMatrix_compl] at hcount
    exact hb (hasBook_of_common_ge Gᶜ i j ⟨hne, (graphMatrix_zero_iff G i j).mp he⟩
      (by omega))

theorem upperBound_of_no_avoiding {m n : ℕ} (hm : (m : ℤ) = r + 1) (hn : (n : ℤ) = b + 1)
    (h : ∀ A : Fin N → Fin N → ℤ, ¬ Avoiding r b A) : UpperBound m n N := by
  classical
  intro G
  by_cases hr : HasBook G m
  · exact Or.inl hr
  · right
    by_contra hb
    exact h (graphMatrix G) (avoiding_graphMatrix hm hn G hr hb)

def redNeighbors (A : Fin N → Fin N → ℤ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => A i j = 1)

def blueNeighbors (A : Fin N → Fin N → ℤ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => i ≠ j ∧ A i j = 0)

def redCommon (A : Fin N → Fin N → ℤ) (i j : Fin N) : Finset (Fin N) :=
  redNeighbors A i ∩ redNeighbors A j

def blueCommon (A : Fin N → Fin N → ℤ) (i j : Fin N) : Finset (Fin N) :=
  blueNeighbors A i ∩ blueNeighbors A j

@[simp] theorem mem_redNeighbors {A : Fin N → Fin N → ℤ} {i j : Fin N} :
    j ∈ redNeighbors A i ↔ A i j = 1 := by simp [redNeighbors]

@[simp] theorem mem_blueNeighbors {A : Fin N → Fin N → ℤ} {i j : Fin N} :
    j ∈ blueNeighbors A i ↔ i ≠ j ∧ A i j = 0 := by simp [blueNeighbors]

@[simp] theorem mem_redCommon {A : Fin N → Fin N → ℤ} {i j k : Fin N} :
    k ∈ redCommon A i j ↔ A i k = 1 ∧ A j k = 1 := by simp [redCommon]

@[simp] theorem mem_blueCommon {A : Fin N → Fin N → ℤ} {i j k : Fin N} :
    k ∈ blueCommon A i j ↔ (i ≠ k ∧ A i k = 0) ∧ (j ≠ k ∧ A j k = 0) := by
  simp [blueCommon]

def ind (s : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ s then 1 else 0

theorem sum_ind (s : Finset (Fin N)) : (∑ i, ind s i) = (s.card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter]
  simp

theorem card_redNeighbors (h : Avoiding r b A) (i : Fin N) :
    ((redNeighbors A i).card : ℤ) = deg A i := by
  rw [← sum_ind, deg]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary i j with hj | hj <;> simp [ind, hj]

theorem card_redCommon (h : Avoiding r b A) (i j : Fin N) :
    ((redCommon A i j).card : ℤ) = common A i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm k j]
  rcases h.binary i k with hi | hi <;>
    rcases h.binary j k with hj | hj <;> simp [ind, hi, hj]

/-- Inclusion–exclusion counts every vertex once using three red neighbourhoods and the common blue
neighbourhood of the triangle. -/
theorem triangle_neighborhoods (h : Avoiding r b A)
    {a b' c : Fin N} (hab : A a b' = 1) (hac : A a c = 1) (hbc : A b' c = 1) :
    deg A a + deg A b' + deg A c +
        ((redNeighbors A c ∩ redCommon A a b').card : ℤ) +
        ((blueNeighbors A c ∩ blueCommon A a b').card : ℤ) =
      (N : ℤ) + common A a b' + common A a c + common A b' c := by
  have hba := (h.symm b' a).trans hab
  have hca := (h.symm c a).trans hac
  have hcb := (h.symm c b').trans hbc
  have hpoint (k : Fin N) :
      ind (redNeighbors A a) k + ind (redNeighbors A b') k + ind (redNeighbors A c) k +
        ind (redNeighbors A c ∩ redCommon A a b') k +
        ind (blueNeighbors A c ∩ blueCommon A a b') k =
      1 + ind (redCommon A a b') k + ind (redCommon A a c) k + ind (redCommon A b' c) k := by
    rcases eq_or_ne k a with rfl | ha
    · simp [ind, h.loopless, hba, hca]
    rcases eq_or_ne k b' with rfl | hb
    · simp [ind, h.loopless, hab, hcb]
    rcases eq_or_ne k c with rfl | hc
    · simp [ind, h.loopless, hac, hbc]
    rcases h.binary a k with ha' | ha' <;>
      rcases h.binary b' k with hb' | hb' <;>
      rcases h.binary c k with hc' | hc' <;>
      simp [ind, ha', hb', hc', Ne.symm ha, Ne.symm hb, Ne.symm hc]
  have hsum := Finset.sum_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ from rfl)
    (fun k _ => hpoint k)
  simp only [Finset.sum_add_distrib, sum_ind, card_redNeighbors h, card_redCommon h] at hsum
  simpa using hsum

def tri (A : Fin N → Fin N → ℤ) (i j k : Fin N) : ℤ :=
  A i j * A j k * A k i

theorem tri_last (h : Avoiding r b A) (i j k : Fin N) :
    tri A i j k = tri A i k j := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

theorem tri_row (h : Avoiding r b A) (i j : Fin N) :
    (∑ k, tri A i j k) = A i j * common A i j := by
  unfold tri common
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm j k, h.symm k i]
  ring

end LeapsInBounds.Proofs.B314.Base

/- Page exclusion and incidence inequalities from B315.Elementary. -/
namespace LeapsInBounds.Proofs.B314.Basic
open Finset LeapsInBounds.Proofs.B314.Base
set_option maxHeartbeats 2500000

variable {V : Type} [Fintype V]
theorem even_double_sum [LinearOrder V] (f : V → V → ℤ) (sym : ∀ v w, f v w = f w v)
    (diag : ∀ v, f v v = 0) : ∃ z, ∑ v, ∑ w, f v w = 2 * z := by
  refine ⟨∑ v, ∑ w, if v < w then f v w else 0, ?_⟩
  have split (v w : V) : f v w = (if v < w then f v w else 0) + (if w < v then f w v else 0) := by
    rcases lt_trichotomy v w with h | rfl | h
    · simp [h, h.not_gt]
    · simp [diag]
    · simp [h, h.not_gt, sym v w]
  conv_lhs => rw [show (∑ v, ∑ w, f v w) = ∑ v, ∑ w, ((if v < w then f v w else 0) +
      (if w < v then f w v else 0)) from by simp only [← split]]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun v w => if w < v then f w v else 0)]
  ring

section Matrix
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

/-- With `r = 2`, a red edge has no three distinct common red neighbours. -/
theorem pair_excl (h : Avoiding 2 b A) {u v x y z : Fin N} (huv : A u v = 1)
    (hx : A u x = 1 ∧ A v x = 1) (hy : A u y = 1 ∧ A v y = 1) (hz : A u z = 1 ∧ A v z = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hc := h.red_cap u v huv
  rw [← card_redCommon h u v] at hc
  have hsub : ({x, y, z} : Finset (Fin N)) ⊆ redCommon A u v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_redCommon.mpr hx
    · exact mem_redCommon.mpr hy
    · exact mem_redCommon.mpr hz
  have h3 : ({x, y, z} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

/-- With `r = 2`, the degrees of a red `K_4` sum to at most `N + 8`: a vertex outside is red to at most one of
its four vertices. -/
theorem k4_deg (h : Avoiding 2 b A) {a c d e : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ (N : ℤ) + 8 := by
  have hca := (h.symm c a).trans hac
  have hda := (h.symm d a).trans had
  have hea := (h.symm e a).trans hae
  have hdc := (h.symm d c).trans hcd
  have hec := (h.symm e c).trans hce
  have hed := (h.symm e d).trans hde
  have point (x : Fin N) : A a x + A c x + A d x + A e x ≤ 1 + 2 * ind {a, c, d, e} x := by
    have la := h.loopless a
    have lc := h.loopless c
    have ld := h.loopless d
    have le := h.loopless e
    have ba := h.binary a x
    have bc := h.binary c x
    have bd := h.binary d x
    have be := h.binary e x
    by_cases hx : x ∈ ({a, c, d, e} : Finset (Fin N))
    · have hi : ind {a, c, d, e} x = 1 := by simp only [ind, hx, ite_true]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · have hi : ind {a, c, d, e} x = 0 := by simp only [ind, hx, ite_false]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨xa, xc, xd, xe⟩ := hx
      have nac : ¬ (A a x = 1 ∧ A c x = 1) := fun hh =>
        pair_excl h hac ⟨had, hcd⟩ ⟨hae, hce⟩ hh (red_ne h hde) (Ne.symm xd) (Ne.symm xe)
      have nad : ¬ (A a x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h had ⟨hac, hdc⟩ ⟨hae, hde⟩ hh (red_ne h hce) (Ne.symm xc) (Ne.symm xe)
      have nae : ¬ (A a x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hae ⟨hac, hec⟩ ⟨had, hed⟩ hh (red_ne h hcd) (Ne.symm xc) (Ne.symm xd)
      have ncd : ¬ (A c x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h hcd ⟨hca, hda⟩ ⟨hce, hde⟩ hh (red_ne h hae) (Ne.symm xa) (Ne.symm xe)
      have nce : ¬ (A c x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hce ⟨hca, hea⟩ ⟨hcd, hed⟩ hh (red_ne h had) (Ne.symm xa) (Ne.symm xd)
      have nde : ¬ (A d x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hde ⟨hda, hea⟩ ⟨hdc, hec⟩ hh (red_ne h hac) (Ne.symm xa) (Ne.symm xc)
      clear xa xc xd xe la lc ld le
      rcases ba with ba | ba <;> rcases bc with bc | bc <;> rcases bd with bd | bd <;>
        rcases be with be | be <;> omega
  have hsum : deg A a + deg A c + deg A d + deg A e = ∑ x, (A a x + A c x + A d x + A e x) := by
    simp only [deg, Finset.sum_add_distrib]
  have hle : (∑ x, (A a x + A c x + A d x + A e x)) ≤ ∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x) :=
    Finset.sum_le_sum (fun x _ => point x)
  have hcard : (({a, c, d, e} : Finset (Fin N)).card : ℤ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have hr : (∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x)) = (N : ℤ) + 2 * (({a, c, d, e} : Finset (Fin N)).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
    simp
  omega

end Matrix

namespace Edge
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

theorem cross (h : Avoiding 2 b A) (i j : Fin N) :
    common A i j = ∑ z, A i z * A j z := by
  unfold common
  exact Finset.sum_congr rfl fun z _ => by rw [h.symm z j]

def miss (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) : ℤ :=
  if A i z = 0 ∧ A j z = 0 ∧ A k z = 0 ∧ A l z = 0 then 1 else 0

theorem refined (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0) :
    deg A i + deg A j + (∑ z, miss A i j k l z) + deficit 2 b A k l ≤
      b + common A i j + common A i k + common A j k + common A i l + common A j l := by
  have point (z : Fin N) :
      (A i z + A j z - A i z * A j z) + (A k z + A l z - A k z * A l z) +
        (if z = i then 1 else 0) + (if z = j then 1 else 0) + miss A i j k l z ≤
      1 + A i z * A k z + A j z * A k z + A i z * A l z + A j z * A l z := by
    by_cases zi : z = i
    · subst z
      rw [h.symm j i,h.symm k i,h.symm l i]
      norm_num [miss,h.loopless,h.symm j i,e,p,r,red_ne h e]
    by_cases zj : z = j
    · subst z
      rw [h.symm k j,h.symm l j]
      norm_num [miss,h.loopless,e,q,t,zi]
    rcases h.binary i z with x | x <;> rcases h.binary j z with y | y <;>
      rcases h.binary k z with u | u <;> rcases h.binary l z with v | v <;>
      norm_num [miss,zi,zj,x,y,u,v]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun z _ => point z
  have degree (x : Fin N) : (∑ z, A x z) = deg A x := rfl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← cross h,degree] at tot
  have near := blue_pair_red_common 2 b k l ne blue
  omega

theorem miss_nn (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) :
    0 ≤ miss A i j k l z := by unfold miss; split <;> decide

end Edge
end LeapsInBounds.Proofs.B314.Basic
