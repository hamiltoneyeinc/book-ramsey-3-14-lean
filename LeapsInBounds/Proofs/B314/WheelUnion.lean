module
public import LeapsInBounds.Proofs.B314.WheelPair

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Arc
open Finset Base
open Basic.Edge (cross)
set_option maxHeartbeats 3200000
variable {A:M} {p u v:V} {f:ℕ→V} {n:ℕ} (w:Arc A p f n) (h:Avoid A)

def reach (A:M) (u v z:V) := A u z + A v z - A u z*A v z

include w h
/-- Each neighbour of the pivot off the cycle can enlarge a union
by at most one. Count the common neighbours in the exterior separately. -/
theorem unionBound (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) :
    deg A u+deg A v-common A u v ≤ 12-(n:ℤ) +
      (∑ i∈range n,reach A u v (f i)) + ∑ z∈blueNeighbors A p,reach A u v z:=by
  let R:=(range n).image f
  let B:=blueNeighbors A p
  have inj:Set.InjOn f ↑(range n):=fun _ a _ b => w.distinct (mem_range.mp a) (mem_range.mp b)
  have ds:Disjoint R B:=by
    apply disjoint_left.mpr
    intro z hz hb
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    have:=(w.run i).1.py.1
    have:=(mem_blueNeighbors.mp hb).2
    omega
  have pn:p∉R∪B:=by
    intro m
    rcases mem_union.mp m with a|a
    · obtain ⟨i,_,e⟩:=mem_image.mp a
      exact red_ne h (w.run i).1.py.1 e.symm
    exact (mem_blueNeighbors.mp a).1 rfl
  let S:=insert p (R∪B)
  have sz:((univ \ S).card:ℤ)=12-n:=by
    have b:=w.exterior h
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold S
    rw [card_insert_of_notMem pn,card_union_of_disjoint ds]
    unfold R B
    rw [card_image_of_injOn inj,card_range]
    have:=w.len.2
    omega
  have rest:=sum_le_sum (s:=univ \ S) (f:=reach A u v) (g:=fun _ => (1:ℤ))
    fun z _ => by
      rcases h.binary u z with a|a <;> rcases h.binary v z with b|b <;> simp [reach,a,b]
  rw [sum_const,nsmul_eq_mul,mul_one,sz] at rest
  have eq:(∑ z,reach A u v z)=deg A u+deg A v-common A u v:=by
    rw [cross h]
    simp only [reach,deg,sum_sub_distrib,sum_add_distrib]
  have zero:reach A u v p=0:=by
    simp [reach,rev h (mem_blueNeighbors.mp hu).2,rev h (mem_blueNeighbors.mp hv).2]
  rw [←eq,←sum_sdiff (subset_univ S)]
  rw [add_assoc (12-(n:ℤ))]
  apply add_le_add rest
  unfold S
  rw [sum_insert pn,zero,zero_add,sum_union ds]
  unfold R
  rw [sum_image inj]

theorem sidesBound (u:V) (i:ℕ):
    A (f (i+(n-1))) u + A (f (i+1)) u +
      (∑ z∈blueNeighbors A p,A (f i) z*A u z) ≤ common A (f i) u:=by
  have len:=w.len
  have pos:0<n:=by omega
  have sub:({(i+(n-1))%n,(i+1)%n}:Finset ℕ)⊆range n:=by
    simp [insert_subset_iff,Nat.mod_lt _ pos]
  have ne:(i+(n-1))%n≠(i+1)%n:=by
    intro e
    have bad:=(Nat.ModEq.add_left_cancel' i e).eq_of_lt_of_lt
      (show n-1<n by omega) (show 1<n by omega)
    omega
  have low:=sum_le_sum_of_subset_of_nonneg (f:=fun j => A (f j) (f i)*A (f j) u) sub
    (fun j _ _ => by rcases h.binary (f j) (f i) with e|e <;>
      rcases h.binary (f j) u with g|g <;> simp [e,g])
  have prev:=rev h (w.run (i+(n-1))).1.qy.1
  rw [show i+(n-1)+1=i+n by omega,w.period] at prev
  rw [sum_pair ne,w.modEq,w.modEq,prev,(w.run i).1.qy.1,one_mul,one_mul] at low
  exact (add_le_add_left low _).trans (w.splitCommon h (f i) u)

/-- A tip uses at least three of the four rows missing its two
positions. A neighbour sharing two rim hits has only one left. -/
theorem roomAt (ht:u∈blueNeighbors A p) (i:ℕ)
    (a:A (f i) u=1) (b:A (f (i+1)) u=1) (e:A u v=1)
    (d:2≤∑ j∈range n,A (f j) u*A (f j) v):
    (∑ z∈blueNeighbors A p,A u z)+(∑ z∈blueNeighbors A p,A v z) ≤
      5+∑ z∈blueNeighbors A p,spend A f v i z:=by
  let B:=blueNeighbors A p
  have none:(∑ z∈B,A u z*A v z)≤0:=by
    unfold B
    linarith only [w.splitCommon h u v,h.red_cap _ _ e,d]
  have line (z:V) (_:z∈B) :
      A u z+A v z + A (f i) z+A (f (i+1)) z ≤
        1 + spend A f u i z + spend A f v i z + A (f i) z*A (f (i+1)) z +
          A u z*A v z - (if z=u then 1 else 0):=by
    by_cases q:z=u
    · subst z
      simp [spend,a,b,h.loopless,rev h e]
    unfold spend
    rw [ite_eq_right q]
    rcases h.binary u z with j|j <;> rcases h.binary v z with k|k <;>
      rcases h.binary (f i) z with s|s <;> rcases h.binary (f (i+1)) z with t|t <;>
        simp only [j,k,s,t] <;> decide
  have total:=sum_le_sum line
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_ite_eq'] at total
  unfold B at total none
  rw [ite_eq_left ht] at total
  linarith! only [total,none,w.col h i,w.col h (i+1),w.overlap h i,w.exterior h,
    w.upper h i a b]
