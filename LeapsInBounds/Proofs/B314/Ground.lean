module

public import LeapsInBounds.Proofs.B314.Base

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
set_option maxHeartbeats 2500000

section

abbrev V := Fin 32
abbrev M := V → V → ℤ
abbrev Avoid (A : M) := Avoiding 2 13 A
def mass (A : M) := ∑ i, deg A i

structure Range (A : M) : Prop where
  low : ∀ v, 9 ≤ deg A v
  high : ∀ v, deg A v ≤ 12
  upper : mass A ≤ 374
  lower : 332 ≤ mass A

theorem mass_low {A : M} (h : Avoid A) : 332 ≤ mass A := by
  have bd (i : V) : beta 32 2 13 (deg A i) ≤ 19 * deg A i - 197 := by
    have q : 0 ≤ (deg A i - 10) * (deg A i - 11) := by
      by_cases h10 : deg A i ≤ 10
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    norm_num [beta]
    nlinarith only [q]
  have s := sum_le_sum (s := univ) fun i _ => bd i
  rw [← global_deficit_sum 2 13 h.symm, sum_sub_distrib, ← mul_sum] at s
  norm_num at s
  change (∑ i, rowDeficit 2 13 A i) ≤ 19 * mass A - 6304 at s
  have nn : 0 ≤ ∑ i, rowDeficit 2 13 A i :=
    sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  omega

end

end LeapsInBounds.Proofs.B314
