module
public import LeapsInBounds.Proofs.B314.EightReduction

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile
set_option maxHeartbeats 1500000

variable {A:M} {p a b' z v:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f 8 x) (o:Order (blueNeighbors A p) l) (r:l.map x=a8)

def lone (t:ℕ) := (a8:Multiset ℕ).count t == 1

include o r in
theorem pick {t:ℕ} (ht:lone t) :
    ∃ u∈blueNeighbors A p, x u=t ∧ Unique (blueNeighbors A p) x u := by
  rw [lone,beq_iff_eq,← r,←Multiset.map_coe,o.same,Multiset.count_map] at ht
  change ((blueNeighbors A p).filter (fun u => t=x u)).card=1 at ht
  obtain ⟨u,e⟩:=card_eq_one.mp ht
  have eq (z:V) : z∈blueNeighbors A p ∧ t=x z ↔ z=u := by
    simpa only [mem_filter,mem_singleton] using (show z∈(blueNeighbors A p).filter (fun u => t=x u) ↔ z∈({u}:Finset V) by rw [e])
  obtain ⟨m,g⟩:=(eq u).mpr rfl
  exact ⟨u,m,g.symm,fun z hz e => (eq z).mp ⟨hz,g.trans e.symm⟩⟩

def colSet (k:ℕ) := (range 8).filter (k.testBit · = true)
def coeff (k t:ℕ) : ℤ := ∑ i∈colSet k, (b t i:ℤ)
def charge (z i:ℕ) (d:ℤ) : ℤ :=
  (if b z i = 1 then 2 else d-6) - digit 8 z (i+7) - digit 8 z (i+1)

def prices (t u z v k:ℕ) :=
  ([9,10,11,12].all fun d => decide ((∑ i∈colSet k, charge z i d) = 3*d-18)) &&
  a8.all fun y => decide (2+Eleven.eqv t y+Eleven.eqv u y ≤ coeff k y+Eleven.eqv v y)

include h w o r
theorem bound (ha:a∈blueNeighbors A p) (hb:b'∈blueNeighbors A p)
    (hz:z∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (ua:Unique (blueNeighbors A p) x a) (ub:Unique (blueNeighbors A p) x b')
    (uv:Unique (blueNeighbors A p) x v)
    (az:A a z=1) (bz:A b' z=1)
    {k:ℕ} (c:prices (x a) (x b') (x z) (x v) k) :
    2*(deg A z-common A p z)+2 ≤ 3*deg A z-18+A z v := by
  rw [prices,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at c
  have cost:=of_decide_eq_true (c.1 (deg A z) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false];have:=(ranges h).low z
    have:=(ranges h).high z; omega))
  let B:=blueNeighbors A p
  have cap (i:ℕ) (hi:i∈colSet k):
      (∑ y∈B,A (f i) y*A z y) ≤ charge (x z) i (deg A z) := by
    have q:=w.arc.sidesBound h z i
    change A (f (i+7)) z+A (f (i+1)) z+_ ≤ _ at q
    rw [←dig w hz,←dig w hz] at q
    have e:=val w hz (mem_range.mp (mem_filter.mp hi).1)
    have ne:f i≠z:=fun g => by
      have m:=(w.arc.run i).1.py.1
      rw [g,(mem_blueNeighbors.mp hz).2] at m
      contradiction
    unfold charge
    unfold B
    split
    · have:=h.red_cap _ _ (show A (f i) z=1 by omega)
      omega
    have:=h.binary (f i) z
    have:=blueBound h ne (by omega)
    have:=(w.arc.run i).1.dy
    omega
  have total:=sum_le_sum cap
  rw [cost,sum_comm] at total
  have line (y:V) (hy:y∈B) :
      2*A z y+Eleven.eqv (x a) (x y)*A z y+Eleven.eqv (x b') (x y)*A z y ≤
        (∑ i∈colSet k,A (f i) y*A z y)+Eleven.eqv (x v) (x y)*A z y := by
    have m:x y∈a8:=r ▸ List.mem_map.mpr ⟨y,(o.mem y).mpr hy,rfl⟩
    have t:=of_decide_eq_true (c.2 _ m)
    have e:coeff k (x y)=∑ i∈colSet k,A (f i) y:=
      sum_congr rfl fun i hi => val w hy (mem_range.mp (mem_filter.mp hi).1)
    rw [e] at t
    rw [←sum_mul]
    rcases h.binary z y with a|a <;> simp [a,t]
  have sole {u:V} (hu:u∈B) (eu:Unique B x u):
      (∑ y∈B,Eleven.eqv (x u) (x y)*A z y)=A z u := by
    rw [sum_eq_single_of_mem u hu]
    · simp [Eleven.eqv]
    intro y hy ne
    simp [Eleven.eqv,show x y≠x u from fun q => ne (eu y hy q)]
  have t:=sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,
    sole ha ua,sole hb ub,sole hv uv,rev h az,rev h bz] at t
  have e:(∑ y∈B,A z y)=deg A z-common A p z:=(w.arc.load h hz).1
  rw [e] at t
  exact (show _ ≤ _ from by simpa only [add_assoc,one_add_one_eq_two] using t.trans (add_le_add_left total (A z v)))

omit o r in
theorem rimSize (hz:z∈blueNeighbors A p) :
    (((rim A p ∩ redNeighbors A z).card):ℤ)=mass 8 (x z) := by
  have eq:rim A p=(range 8).image f:=by
    ext y
    constructor
    · intro hy
      by_contra bad
      exact isolated h w (mem_sdiff.mpr ⟨mem_redNeighbors.mpr (memRim.mp hy).1.1,bad⟩) hy
    intro hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact memRim.mpr ⟨(w.arc.run i).1.py,(w.arc.run i).1.dy⟩
  rw [count w hz,←sum_image (f:=fun y => A y z) (frame w).2,←eq,←filter_mem_eq_inter,
    ←sum_boole]
  apply sum_congr rfl
  intro y _
  simp only [mem_redNeighbors,h.symm y z]
  rcases h.binary z y with e|e <;> simp [e]

def linked (t:ℕ) := mass 8 t == 4 && (List.range 8).all fun j =>
  b t j == 0 || mark 8 t j || mark 8 t ((j+7)%8)

omit o r in
theorem onRim (ha:a∈blueNeighbors A p) (e:linked (x a))
    {q:V} (hq:q∈rim A p) (aq:A a q=1) : q∈rim A a := by
  have m:q∈(range 8).image f:=by
    by_contra bad
    exact isolated h w (mem_sdiff.mpr ⟨mem_redNeighbors.mpr (memRim.mp hq).1.1,bad⟩) hq
  obtain ⟨i,hi,rfl⟩:=mem_image.mp m
  have j:=mem_range.mp hi
  rw [linked,Bool.and_eq_true] at e
  have r:=List.all_eq_true.mp e.2 i (List.mem_range.mpr j)
  simp only [Bool.or_eq_true,beq_iff_eq] at r
  refine memRim.mpr ⟨?_,(w.arc.run i).1.dy⟩
  rcases r with (k|k)|k
  · have:=val w ha j
    rw [k,rev h aq] at this
    contradiction
  · obtain ⟨u,v⟩:=atMark h w ha j k
    exact flip h (w.tight h i _ ha u v).2.2.1
  obtain ⟨u,v⟩:=atMark h w ha (Nat.mod_lt _ (by decide)) k
  have c:=(w.tight h _ _ ha u v).2.2.2.1
  rw [←w.arc.modEq,show ((i+7)%8+1)%8=i by omega] at c
  exact flip h c

omit o r in
theorem opposite (ha:a∈blueNeighbors A p) (e:linked (x a)) (d:deg A a=12)
    {i:ℕ} (hi:i<8) (m:mark 8 (x a) i) :
    rim A a ∩ redNeighbors A p ⊆ rim A p := by
  obtain ⟨s,t⟩:=atMark h w ha hi m
  obtain ⟨_,_,u,v,_⟩:=w.tight h _ _ ha s t
  have q:=(w.arc.run i).1
  obtain ⟨g,y,_,w',_⟩:=eight_of_spoke h (show Spoke A a _ _ from
    ⟨d,q.dq,q.dy,flip h v,flip h u,q.qy⟩)
  have hp:p∈blueNeighbors A a:=mem_blueNeighbors.mpr
    ⟨(mem_blueNeighbors.mp ha).1.symm,rev h (mem_blueNeighbors.mp ha).2⟩
  have sz:=rimSize h w' hp
  have cap:=of_decide_eq_true (List.all_eq_true.mp
    (show (words 8).all (fun t => decide (mass 8 t≤4)) by decide +kernel) _ (w'.realizes _ hp).1)
  have sub:rim A p ∩ redNeighbors A a ⊆ rim A a ∩ redNeighbors A p:=by
    intro z hz
    obtain ⟨r,j⟩:=mem_inter.mp hz
    exact mem_inter.mpr ⟨onRim h w ha e r (mem_redNeighbors.mp j),mem_redNeighbors.mpr (memRim.mp r).1.1⟩
  have:=rimSize h w ha
  rw [linked,Bool.and_eq_true,beq_iff_eq] at e
  rw [←eq_of_subset_of_card_le sub (by omega)]
  exact inter_subset_left

def meets (i t u:ℕ) :=
  decide (i<8) && mark 8 t i && linked t &&
  ((List.range 8).any fun j => t.testBit j && u.testBit j) &&
  ((rows 8 a8 i t).all fun y => y.1 &&& mask (· == u) a8 != 0)

theorem contact (ha:a∈blueNeighbors A p) (hz:z∈blueNeighbors A p)
    (uz:Unique (blueNeighbors A p) x z) {i:ℕ} (m:meets i (x a) (x z)) :
    A a z=1 ∧ (deg A a=12 → deg A z=11 ∧
      ∀ s∈outside A p f 8,A s a=1 → A s z≠1) := by
  simp only [meets,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at m
  obtain ⟨⟨⟨⟨hi,j⟩,e⟩,q,hq,za,zz⟩,all⟩:=m
  have t:=member h w o ha hi j
  rw [←r] at all
  have c:=all _ t
  change (adj A l a &&& mask (· == x z) (l.map x) != 0)=true at c
  rw [entry o a hz uz,red,beq_iff_eq] at c
  refine ⟨c,fun d => ?_⟩
  have hit {u:V} (hu:u∈blueNeighbors A p) (u':(x u).testBit q=true):A (f q) u=1:=by
    rw [←val w hu (List.mem_range.mp hq),b,u']
    rfl
  have k:=(w.arc.run q).1
  have ma:=onRim h w ha e (memRim.mpr ⟨k.py,k.dy⟩) (rev h (hit ha za))
  have mz:=(rimPage h d ma c (hit hz zz)).1
  refine ⟨(memRim.mp mz).2,fun s hs sa sz => isolated h w hs ?_⟩
  exact opposite h w ha e d hi j (mem_inter.mpr
    ⟨(rimPage h d mz (rev h sa) (rev h sz)).1,(mem_sdiff.mp hs).1⟩)
