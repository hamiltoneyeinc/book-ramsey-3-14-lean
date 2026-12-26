module
public import LeapsInBounds.Proofs.B314.WheelPair

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {A:M} {p u v z:V} {x:V→ℕ} {f:ℕ→V} (h:Avoid A) (w:Profile A p f 12 x)

def marks (A:M) (f:ℕ→V) (z:V):=∑ i∈range 12,A (f i) z*A (f (i+1)) z

include h w
theorem rim (hu:u∈blueNeighbors A p):common A p u=hits 12 (x u):= by
  rw [←w.arc.rimCount h rfl,hits,←List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,Nat.cast_sum]
  exact sum_congr rfl fun i hi => ((w.realizes u hu).2 i (mem_range.mp hi)).symm

theorem types (hu:u∈blueNeighbors A p):
    4≤hits 12 (x u) ∧ hits 12 (x u)≤6 ∧ marks A f u≤1 ∧
    (hits 12 (x u)=6→∀ i,A (f i) u+A (f (i+1)) u=1):= by
  let pair (z i:ℕ):=bit z i*bit z ((i+1)%12)
  have check:(words 12).all (fun z =>
      ((List.range 4).any fun i => pair z i+pair z (i+4)+pair z (i+8)==3) ||
      (4≤hits 12 z && hits 12 z≤6 &&
       ((List.range 12).map fun i => bit z i*bit z ((i+1)%12)).sum≤1 &&
       (hits 12 z != 6 || (List.range 12).all fun i => bit z i+bit z ((i+1)%12)==1)))=true:= by
    decide +kernel
  obtain ⟨m,line⟩:=w.realizes u hu
  have t:=List.all_eq_true.mp check _ m
  rw [Bool.or_eq_true] at t
  rcases t with bad|ok
  · obtain ⟨i,hi,b⟩:=List.any_eq_true.mp bad
    rw [List.mem_range] at hi
    have eq (j:ℕ) (hj:j<12):((pair (x u) j:ℕ):ℤ)=A (f j) u*A (f (j+1)) u:= by
      rw [show pair (x u) j=bit (x u) j*bit (x u) ((j+1)%12) by rfl,Nat.cast_mul,
        line j hj,line _ (Nat.mod_lt _ (by decide)),w.arc.modEq]
    have sat (j:ℕ) (hj:j<12):pair (x u) j≤1 ∧
        (pair (x u) j=1→A (f j) u=1∧A (f (j+1)) u=1):= by
      have:=eq j hj
      rcases h.binary (f j) u with r|r <;> rw [r] at this ⊢ <;>
        simp only [one_mul,zero_mul] at this <;> have:=h.binary (f (j+1)) u <;> omega
    have s:=sat i (by omega)
    have r:=sat (i+4) (by omega)
    have q:=sat (i+8) (by omega)
    rw [beq_iff_eq] at b
    exact (w.arc.triple h rfl hu i (s.2 (by omega)).1 (s.2 (by omega)).2
      (r.2 (by omega)).1 (r.2 (by omega)).2 (q.2 (by omega)).1 (q.2 (by omega)).2).elim
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨lo,hi⟩,mb⟩,alt⟩:=ok
  have nxt (i:ℕ):((bit (x u) ((i+1)%12):ℕ):ℤ)=A (f (i+1)) u:=
    (line _ (Nat.mod_lt _ (by decide))).trans (by rw [w.arc.modEq])
  refine ⟨lo,hi,?_,?_⟩
  · rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range] at mb
    have l:=Int.ofNat_le.mpr mb
    rw [Nat.cast_sum] at l
    refine le_trans (le_of_eq (sum_congr rfl ?_)) l
    intro i hi
    rw [Nat.cast_mul,line _ (mem_range.mp hi),nxt]
  intro six i
  have a:=beq_iff_eq.mp (List.all_eq_true.mp (alt.resolve_left (by simp [six])) (i%12)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have b:=congrArg (fun m:ℕ => (m:ℤ)) a
  rw [Nat.cast_add,line _ (Nat.mod_lt _ (by decide)),w.arc.modEq,Nat.mod_add_mod,nxt] at b
  exact b

theorem flanks (hz:z∈blueNeighbors A p) (i:ℕ) (a:A (f i) z=1) (b:A (f (i+1)) z=1)
    (hu:u∈blueNeighbors A p) (uz:A u z=1):
    A (f (i+11)) u=A (f (i+2)) u ∧ A (f (i+11)) u+A (f i) u+A (f (i+1)) u=1:=by
  have high:common A p z≤5:= by
    rw [w.rim h hz]
    have t:=w.types h hz
    by_contra! big
    have:=(t.2.2.2 (by omega) i)
    omega
  have cols (r:ℕ) (v:V) (hv:v∈blueNeighbors A p):
      1≤A (f r) v+A (f (r+1)) v+A (f (r+2)) v ∧
      A (f r) v+A (f (r+1)) v+A (f (r+2)) v≤2:= by
    have:=w.arc.four h r hv
    have:=h.binary (f (r+3)) v
    exact ⟨w.arc.three h r hv,by omega⟩
  have t:=(w.arc.flank h hz i (i+2) a b _ (w.arc.run i).1.pq.1
    (w.arc.run (i+1)).1.qy.1 b (cols i)).2 high u hu (rev h uz)
  have prev:f (i+11+1)=f i:=w.arc.period i
  have next:f (i+11+2)=f (i+1):=by rw [show i+11+2=i+1+12 by omega,w.arc.period]
  have back:=rev h (w.arc.run (i+11)).1.qy.1
  rw [prev] at back
  have s:=(w.arc.flank h hz i (i+11) a b _ (w.arc.run i).1.py.1 back a
    (fun v hv => by have m:=cols (i+11) v hv; rw [prev,next] at m; omega)).2 high u hu (rev h uz)
  exact ⟨by omega,by omega⟩

theorem blank (hu:u∈blueNeighbors A p) (e:hits 12 (x u)=6)
    (hz:z∈blueNeighbors A p) (uz:A u z=1):marks A f z=0:= by
  have alt:=(w.types h hu).2.2.2 e
  apply sum_eq_zero
  intro i _
  rcases h.binary (f i) z with a|a
  · rw [a,zero_mul]
  rcases h.binary (f (i+1)) z with b|b
  · rw [b,mul_zero]
  have t:=w.flanks h hz i a b hu uz
  have l:=alt (i+11)
  rw [show i+11+1=i+12 by rfl,w.arc.period] at l
  have:=alt i
  have r:A (f (i+1)) u+A (f (i+2)) u=1:=alt (i+1)
  omega

theorem shared (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (a:hits 12 (x u)=6) (b:hits 12 (x v)=6):
    3≤∑ z∈blueNeighbors A p,A u z*A v z:= by
  have total:∑ z∈blueNeighbors A p,marks A f z=12:= by
    unfold marks
    rw [sum_comm]
    simp [w.arc.overlap h]
  have line (z:V) (hz:z∈blueNeighbors A p):
      A u z+A v z+marks A f z≤1+A u z*A v z:= by
    have:=(w.types h hz).2.2.1
    rcases h.binary u z with l|l
    · rcases h.binary v z with k|k
      · rw [l,k,mul_zero]; omega
      rw [w.blank h hv b hz k,l,k]; decide
    rw [w.blank h hu a hz l,l,one_mul]; omega
  have t:=sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,total,sum_add_distrib,sum_const,nsmul_eq_mul,w.rows] at t
  linarith! only [t,(w.arc.load h hu).2,(w.arc.load h hv).2]

theorem opposite (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (a:hits 12 (x u)=6) (b:hits 12 (x v)=6) (ne:u≠v) (i:ℕ):
    A (f i) u+A (f i) v=1:= by
  by_contra bad
  have su:=(w.types h hu).2.2.2 a
  have sv:=(w.types h hv).2.2.2 b
  have same:A (f i) u=A (f i) v:= by
    have:=h.binary (f i) u
    have:=h.binary (f i) v
    omega
  have first:A (f 0) u=A (f 0) v:= by
    clear bad
    induction i with
    | zero => exact same
    | succ i ih => exact ih (by have:=su i; have:=sv i; omega)
  have eq (j:ℕ):A (f j) u=A (f j) v:= by
    induction j with
    | zero => exact first
    | succ j ih => have:=su j; have:=sv j; omega
  have cnt:∑ j∈range 12,A (f j) u*A (f j) v=6:= by
    have val:=w.arc.rimCount h rfl u
    rw [w.rim h hu,a] at val
    refine Eq.trans (sum_congr rfl ?_) val
    intro j _
    rw [←eq]
    rcases h.binary (f j) u with r|r <;> simp [r]
  have t:=w.arc.splitCommon h u v
  rw [cnt] at t
  have:=w.shared h hu hv a b
  have:=(ranges h).high u
  have:=(ranges h).high v
  rcases h.binary u v with e|e
  · have:=blueBound h ne e; omega
  have:=h.red_cap _ _ e
  omega

theorem twelveProfile:
    ((blueNeighbors A p).filter (fun v => hits 12 (x v)=6)).card=1 ∧
    ∀ v∈blueNeighbors A p,hits 12 (x v)=6∨hits 12 (x v)=5:= by
  let B:=blueNeighbors A p
  let H:=B.filter fun v => hits 12 (x v)=6
  let L:=B.filter fun v => hits 12 (x v)=4
  have bal:(H.card:ℤ)-L.card=1:=w.quota.1
  have top:H.card≤2:= by
    have e:(H.image (A (f 0)))⊆({0,1}:Finset ℤ):= by
      intro i m
      obtain ⟨v,_,rfl⟩:=mem_image.mp m
      exact mem_insert.mpr ((h.binary _ _).imp_right mem_singleton.mpr)
    have t:=card_le_card e
    rw [card_image_of_injOn] at t
    · exact t.trans (by decide)
    intro u hu v hv eq
    by_contra ne
    obtain ⟨m,a⟩:=mem_filter.mp hu
    obtain ⟨n,b⟩:=mem_filter.mp hv
    have:=w.opposite h m n a b ne 0
    omega
  have one:H.card=1:= by
    by_contra no
    obtain ⟨u,hu,v,hv,ne⟩:=one_lt_card.mp (show 1<H.card by omega)
    obtain ⟨m,a⟩:=mem_filter.mp hu
    obtain ⟨n,b⟩:=mem_filter.mp hv
    have dot {q z:V} (qz:A q z=1):
        (∑ i∈range 12,A (f i) q*A (f i) z)≤2:= by
      have:=w.arc.splitCommon h q z
      have:=h.red_cap _ _ qz
      have pos:0≤∑ r∈blueNeighbors A p,A q r*A z r:= by
        apply sum_nonneg
        intro r _
        rcases h.binary q r with t|t <;> rcases h.binary z r with y|y <;> simp [t,y]
      omega
    have line (z:V) (hz:z∈B):
        A u z*A v z≤ if hits 12 (x z)=4 then (1:ℤ) else 0:= by
      rcases h.binary u z with l|l
      · rw [l,zero_mul]; split <;> decide
      rcases h.binary v z with k|k
      · rw [k,mul_zero]; split <;> decide
      have bound:=add_le_add (dot l) (dot k)
      rw [←sum_add_distrib] at bound
      have opp:=w.opposite h m n a b ne
      simp only [←add_mul,opp,one_mul,w.arc.rimCount h rfl,w.rim h hz] at bound
      have:=(w.types h hz).1
      rw [l,k,ite_eq_left (by omega),one_mul]
    have count:=sum_le_sum line
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at count
    have lim:(∑ z∈B,A u z*A v z)≤(L.card:ℤ):=count
    have t:=(w.shared h m n a b).trans lim
    omega
  refine ⟨one,?_⟩
  intro v hv
  have l:=w.types h hv
  by_contra! e
  have m:v∈L:=mem_filter.mpr ⟨hv,by omega⟩
  have:=card_pos.mpr (show L.Nonempty from ⟨v,m⟩)
  omega
