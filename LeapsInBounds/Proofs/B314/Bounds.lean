module

public import LeapsInBounds.Proofs.B314.Below
public import LeapsInBounds.Proofs.B314.Above
public import LeapsInBounds.Proofs.B314.Deg8
public import LeapsInBounds.Proofs.B314.Deg13
public import LeapsInBounds.Proofs.B314.Global

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
set_option maxHeartbeats 2500000

section
open Sample

variable {A : M} (h : Avoid A)
include h

theorem loose (z : V) : 0 ≤ deg A z ∧ deg A z ≤ 31 := by
  have forbid : z ∉ redNeighbors A z := by simp [h.loopless]
  have room : redNeighbors A z ⊆ univ.erase z := by
    intro w hw
    exact mem_erase.mpr ⟨fun e => by subst w; contradiction, mem_univ _⟩
  have c := card_le_card room
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at c
  have d := card_redNeighbors h z
  exact ⟨deg_nonneg h _, by omega⟩

theorem degrees_8_13 (z : V) : 8 ≤ deg A z ∧ deg A z ≤ 13 := by
  constructor
  · by_contra! l
    apply Belowabsurd h (S := {z}) _ (singleton_nonempty z)
    refine ⟨loose h, ?_⟩
    intro w hw
    have := (loose h z).1
    rw [mem_singleton.mp hw]
    change 0 ≤ deg A z ∧ deg A z ≤ 7
    omega
  by_contra! g
  apply Aboveabsurd h (S := {z}) _ (singleton_nonempty z)
  refine ⟨loose h, ?_⟩
  intro w hw
  have := (loose h z).2
  rw [mem_singleton.mp hw]
  change 14 ≤ deg A z ∧ deg A z ≤ 31
  omega

theorem degrees_9_13 (z : V) : 9 ≤ deg A z ∧ deg A z ≤ 13 := by
  refine ⟨?_, (degrees_8_13 h z).2⟩
  by_contra! l
  have hz : deg A z = 8 := by have := (degrees_8_13 h z).1; omega
  apply Deg8absurd h (S := {z}) _ (singleton_nonempty z)
  refine ⟨degrees_8_13 h, ?_⟩
  intro w hw
  rw [mem_singleton.mp hw, hz]
  decide

theorem degrees (z : V) : 9 ≤ deg A z ∧ deg A z ≤ 12 := by
  refine ⟨(degrees_9_13 h z).1, ?_⟩
  by_contra! g
  have hz : deg A z = 13 := by have := (degrees_9_13 h z).2; omega
  apply Deg13absurd h (S := {z}) _ (singleton_nonempty z)
  refine ⟨degrees_9_13 h, ?_⟩
  intro w hw
  rw [mem_singleton.mp hw, hz]
  decide

theorem even_mass : ∃ z, mass A = 2 * z := by
  let f (i j : V) : ℤ := if i < j then A i j else 0
  have he (i j : V) : A i j = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f, hij, hij.not_gt]
    · simp [f, h.loopless]
    · simp [f, hji, hji.not_gt, h.symm j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  unfold mass deg
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  ring

theorem mass_high : mass A ≤ 374 := by
  obtain ⟨k, hk⟩ := even_mass h
  by_contra! fail
  apply Globalabsurd h _ (by omega) univ_nonempty
  exact ⟨degrees h, fun i _ => degrees h i⟩

theorem ranges : Range A :=
  ⟨fun v => (degrees h v).1, fun v => (degrees h v).2, mass_high h, mass_low h⟩

end

end LeapsInBounds.Proofs.B314
