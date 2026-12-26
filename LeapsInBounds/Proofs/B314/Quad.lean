module

public import LeapsInBounds.Proofs.B314.Pivot

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
set_option maxHeartbeats 2500000

section
open Basic.Edge (cross)

/-- A full 11–11 edge with a common neighbor of degree at least 11. -/
def Tile (A:M):=∃ a b x, Full A a b∧A a x=1∧A b x=1 ∧
  deg A a=11∧deg A b=11∧11≤deg A x

structure Quiet (A:M):Prop where
  h:Avoid A
  no:¬Tile A

section
variable {A:M} {a b x y z:V} (h:Avoid A)
include h

theorem tallTile (t:Tall A):Tile A:= by
  obtain ⟨a,b,ab,da,db⟩:=t
  obtain ⟨x,_,_,ax,bx,_⟩:=pagePair h ab
  obtain ⟨mx,f⟩:=rimPage h da (memRim.mpr ⟨ab,db⟩) ax bx
  exact ⟨b,x,a,f,rev h ab.1,rev h ax,db,(memRim.mp mx).2,by omega⟩

end

section
variable {A:M} {a b x:V} (q:Quiet A)
include q
theorem Quiet.short (da:deg A a=12) (ab:Full A a b):deg A b≤10:=
  lowOfTall q.h (fun t => q.no (tallTile q.h t)) da ab

theorem Quiet.small (da:deg A a=12) (ab:Full A a b):deg A b≤9:= by
  have:=q.short da ab
  by_contra! big
  exact noTwelveTen q.h da (by omega) ab

theorem Quiet.single (da:deg A a=12) (db:10≤deg A b) (e:A a b=1):
    common A a b≤1:= by
  have:=q.h.red_cap _ _ e
  by_contra! z
  have:=q.small da (b:=b) ⟨e,by omega⟩
  omega
end

section
structure Quad (A:M) (a b x y:V):Prop where
  ab:A a b=1
  ax:A a x=1
  ay:A a y=1
  bx:A b x=1
  by':A b y=1
  xy:A x y=1
  da:deg A a=11
  db:deg A b=11
  dx:deg A x=9
  dy:deg A y=9

def oneAt (u v:V):ℤ:= if u=v then 1 else 0

theorem oneAt_sum (v:V):∑ i, oneAt i v=1:= by simp [oneAt]

variable {A:M} {a b x y z:V} (h:Avoid A)
include h

theorem Quad.flip (g:Quad A a b x y):Quad A b a x y:=
  ⟨rev h g.ab,g.bx,g.by',g.ax,g.ay,g.xy,g.db,g.da,g.dx,g.dy⟩

theorem twoBlock (ab:A a b=1) (ax:A a x=1) (ay:A a y=1)
    (bx:A b x=1) (by':A b y=1) (xy:A x y=1) (zx:z≠x) (zy:z≠y):
    A a z + A b z≤1:= by
  have ne:=red_ne h xy
  have e:=twoPages h ab ax bx ay by' ne
  rcases h.binary a z with p|p <;> rcases h.binary b z with q|q
  all_goals try omega
  exact False.elim ((onlyPages h e ax bx ay by' ne p q).elim zx zy)

theorem Quad.weight (g:Quad A a b x y) (z:V):
    A a z + A b z + A x z + A y z =
      1 + 2*oneAt z a + 2*oneAt z b + 2*oneAt z x + 2*oneAt z y:= by
  have pt (w:V):A a w + A b w + A x w + A y w ≤
      1 + 2*oneAt w a + 2*oneAt w b + 2*oneAt w x + 2*oneAt w y:= by
    have ab:=red_ne h g.ab
    have ax:=red_ne h g.ax
    have ay:=red_ne h g.ay
    have bx:=red_ne h g.bx
    have by':=red_ne h g.by'
    have xy:=red_ne h g.xy
    have head:=rev h g.ab
    have p:=rev h g.ax
    have q:=rev h g.bx
    have r:=rev h g.ay
    have s:=rev h g.by'
    have t:=rev h g.xy
    by_cases wa:w=a
    · subst w; norm_num [oneAt,h.loopless,head,p,r,ab,ax,ay]
    by_cases wb:w=b
    · subst w; norm_num [oneAt,h.loopless,g.ab,q,s,wa,bx,by']
    by_cases wx:w=x
    · subst w; norm_num [oneAt,h.loopless,g.ax,g.bx,t,wa,wb,xy]
    by_cases wy:w=y
    · subst w; norm_num [oneAt,h.loopless,g.ay,g.by',g.xy,wa,wb,wx]
    simp only [oneAt,wa,wb,wx,wy,ite_false,mul_zero,add_zero]
    have:=twoBlock h g.ab g.ax g.ay g.bx g.by' g.xy wx wy
    have:=twoBlock h g.ax g.ab g.ay q g.xy g.by' wb wy
    have:=twoBlock h g.ay g.ab g.ax s t g.bx wb wx
    have:=twoBlock h g.bx head g.by' p g.xy g.ay wa wy
    have:=twoBlock h g.by' head g.bx r t g.ax wa wx
    have:=twoBlock h g.xy p q r s g.ab wa wb
    omega
  apply (sum_eq_sum_iff_of_le (s:=univ) (fun w _ => pt w)).mp _ z (mem_univ z)
  have D (v:V):∑ w, A v w=deg A v:=rfl
  simp only [sum_add_distrib,← mul_sum,oneAt_sum,D,g.da,g.db,g.dx,g.dy]
  norm_num

theorem Quad.count (g:Quad A a b x y) (z:V):
    common A a z + common A b z + common A x z + common A y z =
      deg A z + 2 * (A a z + A b z + A x z + A y z):= by
  have p (w:V):
      A a w * A z w + A b w * A z w + A x w * A z w + A y w * A z w =
      A z w + 2 * ((if w=a then A a z else 0) + (if w=b then A b z else 0) +
        (if w=x then A x z else 0) + (if w=y then A y z else 0)):= by
    rw [← add_mul,← add_mul,← add_mul,g.weight h w]
    have term (v:V):oneAt w v * A z w=if w=v then A v z else 0:= by
      by_cases e:w=v
      · subst w; simp [oneAt,h.symm v z]
      simp [oneAt,e]
    simp only [add_mul,mul_assoc,term,one_mul]
    ring
  have s:=sum_congr (s₁:=univ) rfl fun w _ => p w
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,← cross h] at s
  exact s

theorem Quad.external (g:Quad A a b x y) (az:A a z=1) (zb:z≠b)
    (zx:z≠x) (zy:z≠y):
    A b z=0∧A x z=0∧A y z=0∧11≤deg A z ∧
      (deg A z=11→Full A a z):= by
  have za:=(red_ne h az).symm
  have s:=g.weight h z
  simp only [oneAt,za,zb,zx,zy,ite_false,mul_zero,add_zero] at s
  have:=h.binary b z
  have:=h.binary x z
  have:=h.binary y z
  have bz:A b z=0:= by omega
  have xz:A x z=0:= by omega
  have yz:A y z=0:= by omega
  have p:=blueBound h zb.symm bz
  have q:=blueBound h zx.symm xz
  have r:=blueBound h zy.symm yz
  have:=g.db
  have:=g.dx
  have:=g.dy
  have:=g.count h z
  have:=h.red_cap a z az
  exact ⟨bz,xz,yz,by omega,fun d => ⟨az,by omega⟩⟩

end

section

variable {A:M} {a b x y z:V} (h:Avoid A)
include h

theorem selfCommon (z:V):common A z z=deg A z:= by
  rw [← card_redCommon h,redCommon,inter_self,card_redNeighbors h]

end

section
variable {A:M} {a b x y z w:V} (h:Avoid A)
include h
theorem Quad.extSecond (g:Quad A a b x y) (az:A a z=1)
    (zb:z≠b) (zx:z≠x) (zy:z≠y)
    {w:V} (zw:A z w=1):w≠b∧w≠x∧w≠y:= by
  obtain ⟨u,v,t,_⟩:=g.external h az zb zx zy
  have e:=rev h zw
  exact ⟨by rintro rfl; omega,by rintro rfl; omega,by rintro rfl; omega⟩

end

section
variable {A:M} {a b x y z w:V} (q:Quiet A)
include q

theorem Quad.outer (g:Quad A a b x y) (az:A a z=1)
    (zb:z≠b) (zx:z≠x) (zy:z≠y):
    deg A z=12∧5≤common A b z∧6≤common A a z + common A b z:= by
  obtain ⟨bz,xz,yz,lo,fe⟩:=g.external q.h az zb zx zy
  have large {u:V} (au:A a u=1) (ub:u≠b) (ux:u≠x) (uy:u≠y):
      deg A u=12:= by
    obtain ⟨_,_,_,l,f⟩:=g.external q.h au ub ux uy
    have:=(ranges q.h).high u
    by_contra n
    have du:deg A u=11:= by omega
    obtain ⟨r,s,_,ar,ur,_⟩:=pagePair q.h (f du)
    obtain ⟨rb,rx,ry⟩:=g.extSecond q.h au ub ux uy ur
    exact q.no ⟨a,u,r,f du,ar,ur,g.da,du,(g.external q.h ar rb rx ry).2.2.2.1⟩
  have dz:=large az zb zx zy
  have:=q.single dz (by rw [g.da]; decide:10≤deg A a) (rev q.h az)
  rw [comm q.h z a] at this
  have:=g.count q.h z
  have:=g.db
  have:=g.dx
  have:=g.dy
  have:=blueBound q.h zb.symm bz
  have:=blueBound q.h zx.symm xz
  have:=blueBound q.h zy.symm yz
  exact ⟨dz,by omega,by omega⟩

end
end

section
namespace Quad
variable {A:M} {a b x y z u w:V} (q:Quiet A) (g:Quad A a b x y)

def side (A:M) (a b x y:V):=redNeighbors A a \ {b,x,y}
def hits (A:M) (a b x y z:V):=side A a b x y∩redNeighbors A z
def Low (A:M) (a b x y w:V):=
  A a w=0∧A b w=0∧w≠a∧w≠b∧w≠x∧w≠y

theorem memSide:z∈side A a b x y↔A a z=1∧z≠b∧z≠x∧z≠y:= by
  simp [side]
theorem memHits:u∈hits A a b x y z↔u∈side A a b x y∧A z u=1:= by
  simp [hits]
theorem Low.swap (l:Low A a b x y w):Low A b a x y w:=
  ⟨l.2.1,l.1,l.2.2.2.1,l.2.2.1,l.2.2.2.2⟩

include q g
theorem size:(side A a b x y).card=8:= by
  have sub:({b,x,y}:Finset V)⊆redNeighbors A a:= by
    simp [insert_subset_iff,g.ab,g.ax,g.ay]
  have:=card_redNeighbors q.h a
  have:=g.da
  unfold side
  rw [card_sdiff_of_subset sub,card_insert_of_notMem
    (by simp [red_ne q.h g.bx,red_ne q.h g.by']),card_pair (red_ne q.h g.xy)]
  omega

theorem data (m:z∈side A a b x y):
    deg A z=12∧4≤(hits A b a x y z).card ∧
    common A b z=(hits A b a x y z).card + 1:= by
  obtain ⟨az,zb,zx,zy⟩:=memSide.mp m
  obtain ⟨dz,lo,_⟩:=g.outer q az zb zx zy
  obtain ⟨_,xz,yz,_⟩:=g.external q.h az zb zx zy
  have eq:redCommon A b z=insert a (hits A b a x y z):= by
    ext v
    rw [mem_redCommon,mem_insert,memHits,memSide]
    by_cases e:v=a
    · subst v; simp [rev q.h g.ab,rev q.h az]
    have f:A z v=1→v≠x∧v≠y:= fun zv =>
      ⟨by rintro rfl; have:=rev q.h xz; omega,by rintro rfl; have:=rev q.h yz; omega⟩
    grind
  have t:=card_redCommon q.h b z
  rw [eq,card_insert_of_notMem (by simp [memHits,memSide])] at t
  exact ⟨dz,by omega,by omega⟩

theorem countLow (l:Low A a b x y w):
    common A a w=(hits A a b x y w).card + 1 ∧
    ((hits A a b x y w).card:ℤ)≤deg A w - 7:= by
  obtain ⟨aw,bw,wa,wb,wx,wy⟩:=l
  have t:=g.weight q.h w
  simp only [oneAt,wa,wb,wx,wy,ite_false,aw,bw] at t
  have eq:hits A a b x y w=redCommon A a w \ {x,y}:= by
    ext v
    simp only [memHits,memSide,mem_sdiff,mem_redCommon,mem_insert,mem_singleton]
    have f:A w v=1→v≠b:= by rintro h rfl; have:=rev q.h bw; omega
    tauto
  have p:=card_sdiff_add_card_inter (redCommon A a w) {x,y}
  rw [←eq] at p
  have r:(redCommon A a w∩{x,y}).card=1:= by
    rcases q.h.binary x w with c|c
    · have d:A y w=1:= by omega
      rw [inter_insert_of_notMem (by simp [rev q.h c]),inter_singleton_of_mem
        (mem_redCommon.mpr ⟨g.ay,rev q.h d⟩),card_singleton]
    have d:A y w=0:= by omega
    rw [inter_insert_of_mem (mem_redCommon.mpr ⟨g.ax,rev q.h c⟩),
      inter_singleton_of_notMem (by simp [rev q.h d])]
    rfl
  have:=card_redCommon q.h a w
  have:=blueBound q.h wa.symm aw
  have:=g.da
  omega

theorem noMeet (m:z∈side A a b x y)
    (n:u∈side A b a x y) (zu:A z u=1)
    (zw:A z w=1) (uw:A u w=1) (dw:11≤deg A w)
    (out:∃ t, t≠z∧t≠u∧t≠w∧A z t=0∧A u t=0∧A w t=0):False:= by
  have dz:=(g.data q m).1
  have du:=((g.flip q.h).data q n).1
  obtain ⟨t,tz,tu,tw,zt,ut,wt⟩:=out
  have l:=triangle_neighborhoods q.h zu zw uw
  have p:0 < (blueNeighbors A w∩blueCommon A z u).card:=
    card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_blueNeighbors.mpr ⟨tw.symm,wt⟩,
      mem_blueCommon.mpr ⟨⟨tz.symm,zt⟩,⟨tu.symm,ut⟩⟩⟩⟩
  have:=q.single dz (by omega:10≤deg A u) zu
  have:=q.single dz (by omega:10≤deg A w) zw
  have:=q.single du (by omega:10≤deg A w) uw
  norm_num at l
  omega

theorem apart (m:z∈side A a b x y) (l:Low A a b x y w)
    (zw:A z w=1) (dw:11≤deg A w):
    Disjoint (hits A b a x y w) (hits A b a x y z):= by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨n,wu⟩:=memHits.mp hu
  obtain ⟨az,zb,zx,zy⟩:=memSide.mp m
  obtain ⟨bu,ua,ux,uy⟩:=memSide.mp n
  obtain ⟨_,xz,yz,_⟩:=g.external q.h az zb zx zy
  obtain ⟨_,xu,yu,_⟩:=(g.flip q.h).external q.h bu ua ux uy
  apply g.noMeet q m n (memHits.mp hv).2 zw (rev q.h wu) dw
  obtain ⟨aw,bw,wa,wb,wx,wy⟩:=l
  have t:=g.weight q.h w
  simp only [oneAt,wa,wb,wx,wy,ite_false,aw,bw] at t
  rcases q.h.binary x w with c|c
  · exact ⟨x,zx.symm,ux.symm,wx.symm,rev q.h xz,rev q.h xu,rev q.h c⟩
  exact ⟨y,zy.symm,uy.symm,wy.symm,rev q.h yz,rev q.h yu,rev q.h (by omega:A y w=0)⟩

theorem upper (m:z∈side A a b x y):common A a z + common A b z≤6:= by
  obtain ⟨az,zb,zx,zy⟩:=memSide.mp m
  obtain ⟨dz,_,eq⟩:=g.data q m
  have:=q.single dz (by rw [g.da]; decide:10≤deg A a) (rev q.h az)
  rw [comm q.h z a] at this
  have:=blueBound q.h zb.symm (g.external q.h az zb zx zy).1
  have:=g.db
  by_contra! big
  obtain ⟨u,hu⟩:=card_pos.mp (show 0 < (redCommon A a z).card by
    have:=card_redCommon q.h a z; omega)
  obtain ⟨au,zu⟩:=mem_redCommon.mp hu
  obtain ⟨ub,ux,uy⟩:=g.extSecond q.h az zb zx zy zu
  obtain ⟨du,lo,_⟩:=g.data q (memSide.mpr ⟨au,ub,ux,uy⟩)
  have dis:Disjoint (hits A b a x y z) (hits A b a x y u):= by
    apply disjoint_left.mpr
    intro v hv ht
    obtain ⟨n,zv⟩:=memHits.mp hv
    have:=(twoPages q.h zu (rev q.h az) (rev q.h au) zv (memHits.mp ht).2
      (memSide.mp n).2.1.symm).2
    have:=q.single dz (by omega:10≤deg A u) zu
    omega
  have bound:=card_le_card (show hits A b a x y z∪hits A b a x y u⊆side A b a x y
    from union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint dis,(g.flip q.h).size q] at bound
  omega

theorem cap (l:Low A a b x y w) (pos:0 < (hits A a b x y w).card):
    (hits A b a x y w).card≤4:= by
  by_cases dw:11≤deg A w
  · obtain ⟨z,hz⟩:=card_pos.mp pos
    obtain ⟨m,wz⟩:=memHits.mp hz
    have bound:=card_le_card (show hits A b a x y w∪hits A b a x y z⊆side A b a x y
      from union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (g.apart q m l (rev q.h wz) dw),(g.flip q.h).size q] at bound
    have:=(g.data q m).2.1
    omega
  have:=((g.flip q.h).countLow q l.swap).2
  omega

theorem limit (l:Low A a b x y w):
    common A a w + common A b w≤10 ∧
    (common A a w + common A b w=10 →
      (hits A a b x y w).card=4∧(hits A b a x y w).card=4∧11≤deg A w):= by
  have:=g.cap q l
  have:=(g.flip q.h).cap q l.swap
  have:=g.countLow q l
  have:=(g.flip q.h).countLow q l.swap
  have:=(ranges q.h).high w
  omega

theorem saturated (l:Low A a b x y w):
    (hits A a b x y w).card=4∧(hits A b a x y w).card=4∧11≤deg A w:= by
  let L (v:V):=common A a v + common A b v - (A a v * deg A v + A b v * deg A v)
  let R (v:V):=10 - 16 * (A a v + A b v) + 8*(oneAt v a + oneAt v b) +
    8*(oneAt v x + oneAt v y)
  have point (v:V):L v≤R v:= by
    have nab:=red_ne q.h g.ab
    have nax:=red_ne q.h g.ax
    have nay:=red_ne q.h g.ay
    have nbx:=red_ne q.h g.bx
    have nby:=red_ne q.h g.by'
    have nxy:=red_ne q.h g.xy
    by_cases va:v=a
    · subst v
      have:=q.h.red_cap _ _ (rev q.h g.ab)
      norm_num [L,R,oneAt,nab,nax,nay,q.h.loopless,rev q.h g.ab,selfCommon q.h,g.da]
      omega
    by_cases vb:v=b
    · subst v
      have:=q.h.red_cap _ _ g.ab
      norm_num [L,R,oneAt,va,nbx,nby,q.h.loopless,g.ab,selfCommon q.h,g.db]
      omega
    by_cases vx:v=x
    · subst v
      have:=q.h.red_cap _ _ g.ax
      have:=q.h.red_cap _ _ g.bx
      norm_num [L,R,oneAt,va,vb,nxy,g.ax,g.bx,g.dx]
      omega
    by_cases vy:v=y
    · subst v
      have:=q.h.red_cap _ _ g.ay
      have:=q.h.red_cap _ _ g.by'
      norm_num [L,R,oneAt,va,vb,vx,g.ay,g.by',g.dy]
      omega
    simp only [L,R,oneAt,va,vb,vx,vy,ite_false]
    rcases q.h.binary a v with av|av
    · rcases q.h.binary b v with bv|bv
      · have:=(g.limit q ⟨av,bv,va,vb,vx,vy⟩).1
        rw [av,bv]; omega
      have h:=g.flip q.h
      have m:=memSide.mpr ⟨bv,va,vx,vy⟩
      have:=h.upper q m
      rw [av,bv,(h.data q m).1]; omega
    have m:=memSide.mpr ⟨av,vb,vx,vy⟩
    have:=g.upper q m
    rw [av,(g.external q.h av vb vx vy).1,(g.data q m).1]; omega
  have eq:∑ v, L v=∑ v, R v:= by
    have D (v:V):∑ i, A v i=deg A v:=rfl
    simp only [L,R,sum_add_distrib,sum_sub_distrib,←mul_sum,oneAt_sum,common_row_sum,
      D,g.da,g.db]
    norm_num
  have atw:=(sum_eq_sum_iff_of_le (s:=univ) (fun v _ => point v)).mp eq w (mem_univ w)
  apply (g.limit q l).2
  obtain ⟨aw,bw,wa,wb,wx,wy⟩:=l
  norm_num [L,R,oneAt,aw,bw,wa,wb,wx,wy] at atw
  exact atw

theorem matchSet (l:Low A a b x y w) (hz:z∈hits A a b x y w):
    hits A b a x y w=side A b a x y \ hits A b a x y z:= by
  obtain ⟨m,wz⟩:=memHits.mp hz
  obtain ⟨_,sz,dw⟩:=g.saturated q l
  have dis:=g.apart q m l (rev q.h wz) dw
  apply eq_of_subset_of_card_le
  · intro v hv
    exact mem_sdiff.mpr ⟨(memHits.mp hv).1,disjoint_left.mp dis hv⟩
  rw [card_sdiff_of_subset (show hits A b a x y z⊆side A b a x y from inter_subset_left),
    (g.flip q.h).size q]
  have:=(g.data q m).2.1
  omega

theorem separate (l:Low A a b x y w) (k:Low A a b x y u) (ne:w≠u):
    Disjoint (hits A a b x y w) (hits A a b x y u):= by
  apply disjoint_left.mpr
  intro z zw zu
  have eb:=(g.matchSet q l zw).trans (g.matchSet q k zu).symm
  obtain ⟨ca,cb,_⟩:=g.saturated q l
  obtain ⟨v,hv⟩:=card_pos.mp (show 0 < (hits A b a x y w).card by omega)
  have f:=g.flip q.h
  have ea:=(f.matchSet q l.swap hv).trans (f.matchSet q k.swap (eb ▸ hv)).symm
  have dis:Disjoint (hits A a b x y w) (hits A b a x y w):= by
    apply disjoint_left.mpr
    intro t ht hs
    obtain ⟨at',tb,tx,ty⟩:=memSide.mp (memHits.mp ht).1
    have:=(g.external q.h at' tb tx ty).1
    have:=(memSide.mp (memHits.mp hs).1).1
    omega
  have sub:hits A a b x y w∪hits A b a x y w⊆redCommon A w u:= by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_redCommon.mpr ⟨(memHits.mp h).2,(memHits.mp (ea ▸ h:
        t∈hits A a b x y u)).2⟩
    exact mem_redCommon.mpr ⟨(memHits.mp h).2,(memHits.mp (eb ▸ h:
      t∈hits A b a x y u)).2⟩
  have r:=card_le_card sub
  rw [card_union_of_disjoint dis,ca,cb] at r
  have:=card_redCommon q.h w u
  have:=(ranges q.h).high w
  have:=(ranges q.h).high u
  rcases q.h.binary w u with bl|red
  · have:=blueBound q.h ne bl; omega
  have:=q.h.red_cap _ _ red; omega

theorem impossible:False:= by
  let S:=side A x a b y
  have low {v:V} (hv:v∈S):Low A a b x y v:= by
    obtain ⟨xv,va,vb,vy⟩:=memSide.mp hv
    have vx:=(red_ne q.h xv).symm
    have h:=g.weight q.h v
    simp only [oneAt,va,vb,vx,vy,ite_false,xv] at h
    have:=q.h.binary a v
    have:=q.h.binary b v
    have:=q.h.binary y v
    exact ⟨by omega,by omega,va,vb,vx,vy⟩
  have sub:({a,b,y}:Finset V)⊆redNeighbors A x:= by
    simp [insert_subset_iff,rev q.h g.ax,rev q.h g.bx,g.xy]
  have sizeS:S.card=6:= by
    have:=card_redNeighbors q.h x
    have:=g.dx
    unfold S side
    rw [card_sdiff_of_subset sub,card_insert_of_notMem
      (by simp [red_ne q.h g.ab,red_ne q.h g.ay]),card_pair (red_ne q.h g.by')]
    omega
  have d:(↑S:Set V).PairwiseDisjoint (hits A a b x y):=
    fun _ m _ n e => g.separate q (low m) (low n) e
  have bd:=card_le_card (show S.biUnion (hits A a b x y)⊆side A a b x y from
    biUnion_subset.mpr fun _ _ => inter_subset_left)
  rw [card_biUnion d,sum_congr rfl (fun _ m => (g.saturated q (low m)).1),sum_const,
    sizeS,g.size q] at bd
  contradiction

end Quad
end
