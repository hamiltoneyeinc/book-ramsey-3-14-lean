module
public import LeapsInBounds.Proofs.B314.WheelUnion

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base Arc
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 10 x) (h:Avoid A)

def markTen (t:ℕ) : ℤ := ∑ i∈range 10,(bit t i:ℤ)*bit t ((i+1)%10)
def dotTen (t y:ℕ) : ℤ := ∑ i∈range 10,(bit t i:ℤ)*bit y i

theorem tenWords : (words 10).all (fun t =>
    markTen t≤1 && (markTen t == 0 || hits 10 t == 4) &&
    (hits 10 t != 5 || ((t == 341 || t == 682) &&
      ((List.range 10).all fun i => bit t i+bit t ((i+1)%10) == 1) &&
      (words 10).all fun y => markTen y == 0 || dotTen t y == 2)))=true:=by
  decide +kernel

include w
theorem tenDot (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) :
    (∑ i∈range 10,A (f i) u*A (f i) v)=dotTen (x u) (x v):=by
  apply sum_congr rfl
  intro i hi
  rw [(w.realizes u hu).2 i (mem_range.mp hi),(w.realizes v hv).2 i (mem_range.mp hi)]

theorem tenHits (hu:u∈blueNeighbors A p) :
    (∑ i∈range 10,A (f i) u)=(hits 10 (x u):ℤ):=by
  rw [hits,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
  exact sum_congr rfl fun i hi => ((w.realizes _ hu).2 i (mem_range.mp hi)).symm

theorem tenAlt (hv:v∈blueNeighbors A p) (s:hits 10 (x v)=5) :
    (x v=341∨x v=682) ∧ (∀ i,A (f i) v+A (f (i+1)) v=1) ∧
    ∀ t∈words 10,markTen t≠0→dotTen (x v) t=2:=by
  have t:=List.all_eq_true.mp tenWords _ (w.realizes v hv).1
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at t
  obtain ⟨⟨a,b⟩,c⟩:=t.2.resolve_left (not_not.mpr s)
  refine ⟨a,?_,?_⟩
  · intro i
    have e:=beq_iff_eq.mp (List.all_eq_true.mp b _ (List.mem_range.mpr
      (Nat.mod_lt i (by decide:0<10))))
    have l:=(w.realizes v hv).2
    have j:=congrArg (fun z:ℕ => (z:ℤ)) e
    rw [Nat.cast_add,l _ (Nat.mod_lt _ (by decide)),w.arc.modEq,Nat.mod_add_mod,
      l _ (Nat.mod_lt _ (by decide)),w.arc.modEq] at j
    exact j
  intro y hy m
  have d:=List.all_eq_true.mp c y hy
  simp only [Bool.or_eq_true,beq_iff_eq] at d
  exact d.resolve_left m

include h
/-- If a marked row and an alternating row were adjacent then each
would require six pivot neighbours. Only two positions lie off the rim. -/
theorem tenSeparate (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (m:markTen (x u)≠0) (s:hits 10 (x v)=5) : A v u=0:=by
  apply (h.binary _ _).resolve_right
  intro e
  obtain ⟨_,alt,prod⟩:=w.tenAlt hv s
  have dot: (∑ i∈range 10,A (f i) v*A (f i) u)=2:=
    (w.tenDot hv hu).trans (prod _ (w.realizes _ hu).1 m)
  have size:hits 10 (x u)=4:=by
    have t:=List.all_eq_true.mp tenWords _ (w.realizes _ hu).1
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at t
    exact t.1.2.resolve_left m
  have ub:common A p v+common A p u≤11:=by
    have t:=w.arc.unionBound h hv hu
    have sym (z:V) (i:ℕ):A z (f i)=A (f i) z:=h.symm _ _
    simp only [reach,sum_sub_distrib,sum_add_distrib,sym,
      w.tenHits hv,w.tenHits hu,dot,s,size] at t
    have nn:0≤∑ z∈blueNeighbors A p,A v z*A u z:=by
      apply sum_nonneg
      intro z _
      rcases h.binary v z with a|a <;> rcases h.binary u z with b|b <;> simp [a,b]
    have:=h.red_cap _ _ e
    have:=(w.arc.load h hu).1
    have:=(w.arc.load h hv).1
    omega
  obtain ⟨i,a,b⟩:∃ i,A (f i) u=1∧A (f (i+1)) u=1:=by
    by_contra no
    apply m
    apply sum_eq_zero
    intro i hi
    rw [(w.realizes u hu).2 _ (mem_range.mp hi),(w.realizes u hu).2 _ (Nat.mod_lt _ (by decide)),
      w.arc.modEq]
    rcases h.binary (f i) u with r|r
    · rw [r,zero_mul]
    rw [(h.binary (f (i+1)) u).resolve_right (fun k => no ⟨i,r,k⟩),mul_zero]
  have cv:6≤common A p v:=by
    let B:=blueNeighbors A p
    let c (j:ℕ):=∑ z∈B,A (f j) z*A v z
    have bounds (j:ℕ) :
        (A (f j) v=1→c j≤2)∧(A (f j) v=0→c j≤deg A v-8):=by
      have q:=w.arc.sidesBound h v j
      have l:=alt (j+9)
      rw [show j+9+1=j+10 by rfl,w.arc.period] at l
      have r:=alt j
      change A (f (j+9)) v + A (f (j+1)) v+c j ≤ _ at q
      constructor
      · intro a
        have:=h.red_cap _ _ a
        omega
      intro d
      have ne:f j≠v:=by
        intro z
        have t:=(w.arc.run j).1.py.1
        rw [z,(mem_blueNeighbors.mp hv).2] at t
        contradiction
      have t:=blueBound h ne d
      rw [(w.arc.run j).1.dy] at t
      omega
    have cap:=w.arc.roomAt h hu i a b (rev h e)
      (by simp only [mul_comm (A _ u)]; exact le_of_eq dot.symm)
    simp only [spend,add_mul,sum_add_distrib] at cap
    have bound:c i+c (i+1)≤deg A v-6:=by
      have:=alt i
      rcases h.binary (f i) v with t|t
      · have:=(bounds i).2 t
        have:=(bounds (i+1)).1 (by omega)
        omega
      have:=(bounds i).1 t
      have:=(bounds (i+1)).2 (by omega)
      omega
    unfold c B at bound
    linarith only [cap,bound,(w.arc.load h hv).1,(w.arc.load h hu).2]
  have basic (j:ℕ) (z:V) (hz:z∈blueNeighbors A p) :
      1≤A (f j) z+A (f (j+1)) z+A (f (j+2)) z ∧
      A (f j) z+A (f (j+1)) z+A (f (j+2)) z≤2:=by
    have:=w.arc.four h j hz
    have:=h.binary (f (j+3)) z
    exact ⟨w.arc.three h j hz,by omega⟩
  have r:=alt i
  rcases h.binary (f i) v with t|t
  · have j:=rev h (w.arc.run (i+9)).1.qy.1
    rw [show i+9+1=i+10 by rfl,w.arc.period] at j
    have k:=(w.arc.flank h hu i (i+9) a b _ (w.arc.run i).1.py.1 j a
      (fun z hz => by
        have z':=basic (i+9) z hz
        rw [show i+9+1=i+10 by rfl,show i+9+2=i+1+10 by omega,w.arc.period,w.arc.period] at z'
        omega)).2 (by omega) v hv (rev h e)
    have l:=alt (i+9)
    rw [show i+9+1=i+10 by rfl,w.arc.period] at l
    omega
  have k:=(w.arc.flank h hu i (i+2) a b _ (w.arc.run i).1.pq.1
    (w.arc.run (i+1)).1.qy.1 b (basic i)).2 (by omega) v hv (rev h e)
  have l:A (f (i+1)) v+A (f (i+2)) v=1:=alt (i+1)
  omega

theorem noTen : False:=by
  let B:=blueNeighbors A p
  let S:=B.filter fun z => hits 10 (x z)=5
  have sz:S.card=4:=by
    have t:=w.quota
    change (S.card:ℤ)-((B.filter fun z => hits 10 (x z)=3).card:ℤ)=4 ∧
      (10<12→((B.filter fun z => hits 10 (x z)=3).card:ℤ)=0) at t
    have:=t.2 (by decide)
    omega
  have collision:∃ u∈S,∃ v∈S,u≠v∧x u=x v:=by
    by_contra! no
    have sub:S.image x⊆{341,682}:=by
      intro t ht
      obtain ⟨z,hz,rfl⟩:=mem_image.mp ht
      obtain ⟨a,b⟩:=mem_filter.mp hz
      exact mem_insert.mpr ((w.tenAlt a b).1.imp_right mem_singleton.mpr)
    have q:=card_le_card sub
    rw [card_image_of_injOn (fun u hu v hv e => Classical.byContradiction fun ne => no u hu v hv ne e),
      sz,card_pair (by decide)] at q
    omega
  obtain ⟨u,hu,v,hv,ne,eq⟩:=collision
  obtain ⟨a,b⟩:=mem_filter.mp hu
  obtain ⟨c,d⟩:=mem_filter.mp hv
  have same (i:ℕ) (hi:i<10):A (f i) u=A (f i) v:=by
    rw [←(w.realizes u a).2 i hi,←(w.realizes v c).2 i hi,eq]
  have five:(∑ i∈range 10,A (f i) u*A (f i) v)=5:=by
    have z:=w.tenHits c
    rw [d] at z
    refine Eq.trans (sum_congr rfl ?_) z
    intro i hi
    rw [same i (mem_range.mp hi)]
    rcases h.binary (f i) v with t|t <;> simp [t]
  have blue:A u v=0:=by
    apply (h.binary _ _).resolve_right
    intro r
    have nn:0≤∑ z∈B,A u z*A v z:=by
      apply sum_nonneg
      intro z _
      rcases h.binary u z with p|p <;> rcases h.binary v z with q|q <;> simp [p,q]
    unfold B at nn
    linarith only [w.arc.splitCommon h u v,five,h.red_cap _ _ r,nn]
  have line (z:V) (hz:z∈B):reach A u v z+markTen (x z)≤1:=by
    by_cases q:markTen (x z)=0
    · rcases h.binary u z with i|i <;> rcases h.binary v z with j|j <;> simp [reach,i,j,q]
    have t:=List.all_eq_true.mp tenWords _ (w.realizes _ hz).1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    simpa [reach,w.tenSeparate h hz a q b,w.tenSeparate h hz c q d] using t.1.1
  have total:=sum_le_sum line
  have cnt:(∑ z∈B, markTen (x z))=10:=by
    unfold markTen B
    rw [sum_comm]
    rw [sum_congr rfl (fun i hi => w.adjacent i (mem_range.mp hi))]
    simp
  rw [sum_add_distrib,cnt,sum_const,nsmul_eq_mul,mul_one] at total
  unfold B at total
  rw [w.rows] at total
  have r:=w.arc.unionBound h a c
  have rim:(∑ i∈range 10,reach A u v (f i))=5:=by
    have sym (z:V) (i:ℕ):A z (f i)=A (f i) z:=h.symm _ _
    simp only [reach,sum_sub_distrib,sum_add_distrib,sym,
      w.tenHits a,w.tenHits c,b,d,five]
    decide
  have cap:(∑ z∈blueNeighbors A p,reach A u v z)+10≤19:=total
  have:=blueBound h ne blue
  omega
