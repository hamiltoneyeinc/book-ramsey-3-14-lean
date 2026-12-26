module

public import LeapsInBounds.Proofs.B314.Pool
public import LeapsInBounds.Proofs.B314.Checks
public import LeapsInBounds.Proofs.B314.Diamond
public import LeapsInBounds.Proofs.B314.BridgeU
public import LeapsInBounds.Proofs.B314.TermsU
public import LeapsInBounds.Proofs.B314.Bridge9
public import LeapsInBounds.Proofs.B314.Terms9
public import LeapsInBounds.Proofs.B314.Bridge10
public import LeapsInBounds.Proofs.B314.Terms10
public import LeapsInBounds.Proofs.B314.Bridge11
public import LeapsInBounds.Proofs.B314.Terms11
public import LeapsInBounds.Proofs.B314.Bridge12
public import LeapsInBounds.Proofs.B314.Terms12

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

namespace Sample

theorem pool_neg {A:M} (h:Avoid A) (g:Range A) (hp:0≤pool A univ ceilingData):False:= by
  have b:Within A univ BridgeUBand:=
    ⟨fun i => ⟨g.low i,g.high i⟩,fun i _ => ⟨g.low i,g.high i⟩⟩
  have r:Nonpos (F A univ 6 U6) refundPack:= by
    rw [←refund_eq]
    exact ⟨_,neg_nonpos.mpr hp,refund_ok root_iso _⟩
  have z:=(((BridgeUbasis_ok h b).plus (BridgeUQ0_ok h)).plus (BridgeUQ1_ok h)).plus r
  exact conclude z (Fnn _ _ _ _) (by simp [F]) (by decide) (Usample h univ_nonempty) (by decide +kernel)

theorem dominate9 {A:M} (h:Avoid A) (g:Range A):
    bill A (mark A 9) (rates 9)≤pool A (mark A 9) ceilingData:= by
  refine dominate (r:=rate9) (Bridge9basis_ok h (within_mark g 9) g)
    (Bridge9Q0_ok h) (Bridge9Q1_ok h) (Bridge9T_ok h) ?_
  rw [ceiling_eq]
  decide +kernel

theorem dominate10 {A:M} (h:Avoid A) (g:Range A):
    bill A (mark A 10) (rates 10)≤pool A (mark A 10) ceilingData:= by
  refine dominate (r:=rate10) (Bridge10basis_ok h (within_mark g 10) g)
    (Bridge10Q0_ok h) (Bridge10Q1_ok h) (Bridge10T_ok h) ?_
  rw [ceiling_eq]
  decide +kernel

theorem dominate11 {A:M} (h:Avoid A) (g:Range A):
    bill A (mark A 11) (rates 11)≤pool A (mark A 11) ceilingData:= by
  refine dominate (r:=rate11) (Bridge11basis_ok h (within_mark g 11) g)
    (Bridge11Q0_ok h) (Bridge11Q1_ok h) (Bridge11T_ok h) ?_
  rw [ceiling_eq]
  decide +kernel

theorem dominate12 {A:M} (h:Avoid A) (g:Range A):
    bill A (mark A 12) (rates 12)≤pool A (mark A 12) ceilingData:= by
  refine dominate (r:=rate12) (Bridge12basis_ok h (within_mark g 12) g)
    (Bridge12Q0_ok h) (Bridge12Q1_ok h) (Bridge12T_ok h) ?_
  rw [ceiling_eq]
  decide +kernel

theorem high_required {A:M} (h:Avoid A):HighEdge A:= by
  by_contra no
  have g:=ranges h
  have q:=bill_nn h g no pair_checked face_checked
  have r:=add_le_add (add_le_add (add_le_add (dominate9 h g)
    (dominate10 h g)) (dominate11 h g)) (dominate12 h g)
  rw [byDegree_pool g] at r
  exact pool_neg h g (q.trans r)

end Sample

/-- The selected side lies on a triangle with three full sides. -/
theorem requiredTriangle {A:M} (h:Avoid A):
    ∃ a b x, Full A a b∧Full A a x∧Full A b x ∧
      ((deg A a=10∧deg A b=12)∨(deg A a=11∧deg A b=11) ∨
       (deg A a=11∧deg A b=12)):= by
  obtain ⟨i,j,e,c,large⟩:=Sample.high_required h
  have full:Full A i j:=⟨e,c⟩
  obtain ⟨bound,x,p,q⟩:=fullTriangle h full large
  have:=(ranges h).high i
  have:=(ranges h).high j
  rcases le_total (deg A i) (deg A j) with ij|ji
  · exact ⟨i,j,x,full,p,q,by omega⟩
  exact ⟨j,i,x,⟨rev h e,(comm h j i).trans c⟩,q,p,by omega⟩
