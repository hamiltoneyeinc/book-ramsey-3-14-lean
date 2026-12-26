module
public import LeapsInBounds.Proofs.B314.WheelCover

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile.Ring12
open Finset Base
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
variable {A:M} {p u:V} {f:ℕ→V} {x:V→ℕ} (h:Avoid A) (w:Profile A p f 12 x)

include w in
theorem columns_sum {r:List ℕ} (c:Census (blueNeighbors A p) x r) : mass r=8*unit:=by
  have eq:=c (fun t => (weight t:ℤ))
  have lit: (∑ i∈range 12, (8:ℤ)*16^i)=↑(8*unit:ℕ):=by decide +kernel
  have wt (t:ℕ) : (weight t:ℤ)=∑ i∈range 12,(bit t i:ℤ)*16^i:=by
    simp only [weight,indices,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have z:(mass r:ℤ)=total r (fun t => (weight t:ℤ)):=by
    simp [mass,total,List.map_map,Function.comp_def]
  apply Int.ofNat_injective
  change (mass r:ℤ)=↑(8*unit:ℕ)
  rw [z,eq,←lit]
  simp only [wt]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [←sum_mul,w.columns i (mem_range.mp hi)]

include h w in
theorem checked {l ts:List ℕ} (tsm:ts∈products options indices)
    (present:∀ t∈ts,∃ v∈blueNeighbors A p,x v=t)
    (c:Census (blueNeighbors A p) x (ts++l)) : test l ts=true:=by
  have rows:=w.rowCounts h
  have row {i t:ℕ} (m:(i,t)∈indices.zip ts) :
      ∃ v∈blueNeighbors A p,x v=t:=present _ (List.of_mem_zip m).2
  simp only [test,Bool.and_eq_true]
  refine ⟨⟨⟨?_,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
  · have ne:ts≠[]:=by
      intro e
      rw [e] at tsm
      change []∈products options (0::(List.range' 1 11)) at tsm
      rw [products] at tsm
      obtain ⟨_,_,m⟩:=List.mem_flatMap.mp tsm
      simp at m
    simp [ne]
  · rintro ⟨i,t⟩ m
    obtain ⟨v,hv,rfl⟩:=row m
    simp only [pairTest,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq]
    rw [c]
    apply or_iff_not_imp_left.mpr
    intro a
    exact (rows v hv).2.2 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
      (not_not.mp a).1 (not_not.mp a).2
  · intro i hi
    have lt:=List.mem_range.mp hi
    have hj:=Nat.mod_lt (i+5) (show 0<12 by decide)
    have b:=w.bound i lt _ hj (by omega)
    rw [decide_eq_true_eq,c]
    simpa only [both,digit,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt hj] using b
  rintro ⟨i,t⟩ m
  obtain ⟨v,hv,rfl⟩:=row m
  simp only [sideTest,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  rw [c]
  simp only [misses,and_self]
  apply or_iff_not_imp_left.mpr
  intro a
  exact (rows v hv).2.1 (not_not.mp a) _ (Nat.mod_lt _ (by decide))

def ColumnCheck := ∀ ts∈products options indices, recovers ts = true
def RowCheck := ∀ ys∈bags near 5 0, reject ys = true

theorem massEq {ts ys:List ℕ} {u t k:ℕ} (eq:mass (ts ++ u::t::ys)=k) :
    k - mass ts=weight u + mass ys + weight t:=by
  unfold mass at *
  rw [List.map_append,List.map_cons,List.map_cons,List.sum_append,List.sum_cons,List.sum_cons] at eq
  rw [←eq,Nat.add_sub_cancel_left,Nat.add_comm (weight t),←Nat.add_assoc]

theorem excluded {ts ys:List ℕ} {t:ℕ} (r:recovers ts=true) (s:reject ys=true) (l:t∈loose)
    (eq:mass (ts ++ high::t::ys)=8*unit) (ok:test (high::t::ys) ts=true) : False:=by
  have f:=massEq eq
  unfold recovers at r
  dsimp only at r
  rw [f,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at r
  unfold reject at s
  have no:=List.all_eq_true.mp s t l
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at no
  rcases r with r|r
  · exact Ne.symm Bool.false_ne_true (ok.symm.trans ((congrArg (test _) r).trans no.1))
  exact Ne.symm Bool.false_ne_true (ok.symm.trans ((congrArg (test _) r).trans no.2))

include h w
theorem normalized (col:ColumnCheck) (run:RowCheck) (hu:u∈blueNeighbors A p) (e:x u=high) :
    False:=by
  obtain ⟨ts,m,ys,n,t,l,pr,c⟩:=partition h w hu e
  exact excluded (col ts m) (run ys n) l (columns_sum w c) (checked h w m pr c)

theorem impossible (col:ColumnCheck) (run:RowCheck) : False:=by
  obtain ⟨one,_⟩:=w.twelveProfile h
  obtain ⟨u,hu⟩:=card_pos.mp (show 0<(blueNeighbors A p |>.filter
    (fun v => hits 12 (x v)=6)).card by rw [one]; decide)
  obtain ⟨m,s⟩:=mem_filter.mp hu
  have alt:=(w.types h m).2.2.2 s
  obtain ⟨j,start⟩:∃ j:ℕ,A (f j) u=1:=by
    rcases h.binary (f 0) u with a|a
    · exact ⟨1,by simpa [a] using alt 0⟩
    exact ⟨0,a⟩
  obtain ⟨y,g⟩:=(w.arc.shift j).toProfile h
  apply normalized h g col run m
  have check:(words 12).all (fun t => bit t 0 != 1 ||
      !(indices.all fun i => digit t i + digit t (i+1) == 1) || t == high)=true:=by
    decide +kernel
  have q:=List.all_eq_true.mp check _ (g.realizes u m).1
  have b:= (g.realizes u m).2 0 (by decide)
  simp only [Nat.add_zero,start,Nat.cast_eq_one] at b
  have a:(indices.all fun i => digit (y u) i + digit (y u) (i+1) == 1)=true:=by
    apply List.all_eq_true.mpr
    intro i _
    simp only [beq_iff_eq,g.atDigit m,←Nat.add_assoc]
    exact alt (j+i)
  simpa [b,a] using q
