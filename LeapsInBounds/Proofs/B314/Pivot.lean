module

public import LeapsInBounds.Proofs.B314.Force

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Basic.Edge (miss miss_nn)
set_option maxHeartbeats 2500000

section
variable {A:M} (h:Avoid A) {a b x y s:V}
include h

theorem nextPage (e:Full A a b) (p:A a x=1) (q:A b x=1):
    ∃ y, x≠y∧A a y=1∧A b y=1∧redCommon A a b={x,y}:= by
  have n:=card_redCommon h a b
  have:=e.2
  obtain ⟨y,hy,ne⟩:=exists_mem_ne (show 1 < (redCommon A a b).card by omega) x
  exact ⟨y,ne.symm,(mem_redCommon.mp hy).1,(mem_redCommon.mp hy).2,
    Eq.symm (eq_of_subset_of_card_le
      (insert_subset (mem_redCommon.mpr ⟨p,q⟩) (singleton_subset_iff.mpr hy))
      (by rw [card_pair ne.symm]; omega))⟩

/-- Each vertex missing the triangle is either a common red neighbor of the
other two pages or is charged to at least one of the two diamonds. -/
theorem crossCharge (ay:A a y=1) (as':A a s=1):
    ((blueNeighbors A x∩blueCommon A a b).card:ℤ) + 1≤common A y s +
      (∑ z, miss A a b x y z) + (∑ z, miss A a x b s z):= by
  let H:=blueNeighbors A x∩blueCommon A a b
  have point (z:V):ind H z + (if z=a then 1 else 0) ≤
      ind (redCommon A y s) z + miss A a b x y z + miss A a x b s z:= by
    have:=miss_nn A a b x y z
    have:=miss_nn A a x b s z
    by_cases za:z=a
    · subst z
      have ha:a∉H:= fun t => (mem_blueCommon.mp (mem_inter.mp t).2).1.1 rfl
      simp only [ind,ite_eq_right ha,ite_true,mem_redCommon,rev h ay,rev h as',and_self]
      omega
    rw [ite_eq_right za]
    by_cases hz:z∈H
    · obtain ⟨hx,hab⟩:=mem_inter.mp hz
      have xz:=(mem_blueNeighbors.mp hx).2
      obtain ⟨⟨_,az⟩,⟨_,bz⟩⟩:=mem_blueCommon.mp hab
      rcases h.binary y z with yz|yz <;> rcases h.binary s z with sz|sz <;>
        simp [ind,hz,miss,az,bz,xz,yz,sz]
    rw [ind,ite_eq_right hz]
    unfold ind
    split <;> omega
  have w:=sum_le_sum (s:=univ) fun z _ => point z
  rw [sum_add_distrib,sum_ind,sum_ite_eq',ite_eq_left (mem_univ _),
    sum_add_distrib,sum_add_distrib,sum_ind,card_redCommon h] at w
  exact w

theorem sideCap (da:deg A a=12) (ay:A a y=1):
    deg A y + common A a y≤13:= by
  have:=(ranges h).high y
  have:=h.red_cap _ _ ay
  by_contra! fail
  have:=(fullTriangle h (a:=a) (b:=y) ⟨ay,by omega⟩ (by omega)).1
  omega

/-- The non-clique case of a full triangle at a degree-12 pivot.
On either side the new page has degree 11 with a full pivot edge, or
degree 12 with one red page on that edge. -/
theorem pivot12 (da:deg A a=12) (ab:Full A a b) (ax:Full A a x) (bx:Full A b x):
    (deg A b + deg A x≤19∧∃ y, A a y=1∧A b y=1∧A x y=1) ∨
    ∃ y s, x≠y∧b≠s∧y≠s∧A a y=1∧A a s=1∧Full A b y∧Full A x s ∧
      A x y=0∧A b s=0∧A y s=0 ∧
      deg A y + common A a y=13∧deg A s + common A a s=13 ∧
      deficit 2 13 A x y=0∧deficit 2 13 A b s=0∧deficit 2 13 A y s=0:= by
  obtain ⟨y,xy,ay,by',pages⟩:=nextPage h ab ax.1 bx.1
  rcases h.binary x y with blue|red
  case inr =>
    have t:=Basic.k4_deg h ab.1 ax.1 ay bx.1 by' red
    norm_num at t
    have:=(ranges h).low y
    exact .inl ⟨by omega,y,ay,by',red⟩
  obtain ⟨s,bs,as',xs,_⟩:=nextPage h ax ab.1 (rev h bx.1)
  have ys:y≠s:= fun e => by subst s; omega
  have zero:A b s=0:= by
    apply (h.binary b s).resolve_right
    intro w
    have m:s∈redCommon A a b:=mem_redCommon.mpr ⟨as',w⟩
    rw [pages,mem_insert,mem_singleton] at m
    exact m.elim (fun e => red_ne h xs e.symm) ys.symm
  have empty:(redNeighbors A x∩redCommon A a b).card=0:= by
    rw [pages,card_eq_zero,eq_empty_iff_forall_notMem]
    simp [h.loopless,blue]
  have area:=triangle_neighborhoods h ab.1 ax.1 bx.1
  rw [empty,ab.2,ax.2,bx.2] at area
  norm_num at area
  have r:=budget h ab ax.1 bx.1 ay by' xy blue
  have t:=budget h ax ab.1 (rev h bx.1) as' xs bs zero
  rw [ax.2,bx.2] at r
  rw [ab.2,comm h x b,bx.2] at t
  have c:=crossCharge h (x:=x) (b:=b) ay as'
  have:=deficit_nonnegative h x y
  have:=deficit_nonnegative h b s
  have:=h.red_cap _ _ ay
  have:=h.red_cap _ _ as'
  have:=h.red_cap _ _ by'
  have:=h.red_cap _ _ xs
  have yz:A y s=0:=(h.binary y s).resolve_right fun e => by
    have:=h.red_cap _ _ e
    omega
  have:=sideCap h da ay
  have:=sideCap h da as'
  have:=blueBound h ys yz
  have near:=blue_pair_red_common (A:=A) 2 13 y s ys yz
  norm_num at near
  exact .inr ⟨y,s,xy,bs,ys,ay,as',⟨by',by omega⟩,⟨xs,by omega⟩,blue,zero,yz,
    by omega,by omega,by omega,by omega,by omega⟩
end

section
def Eleven (A:M):=∃ i j, Full A i j∧deg A i=11∧deg A j=11

variable {A:M} (h:Avoid A) {a b:V}
include h

theorem flip (e:Full A a b):Full A b a:=
  ⟨rev h e.1,(comm h b a).trans e.2⟩

/-- A full 12–11 edge forces a full 11–11 edge. -/
theorem elevenOfTwelve (ab:Full A a b) (da:deg A a=12) (db:deg A b=11):
    Eleven A:= by
  obtain ⟨_,x,ax,bx⟩:=fullTriangle h ab (by omega)
  rcases pivot12 h da ab ax bx with ⟨small,_⟩|⟨y,s,ne,_,_,ay,_,by',_,blue,_,_,dy,_⟩
  · have:=(ranges h).low x
    omega
  have:=budget h ab ax.1 bx.1 ay by'.1 ne blue
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A a b x y z
  have:=deficit_nonnegative h x y
  have:=ax.2
  have:=bx.2
  have:= by'.2
  have:=h.red_cap _ _ ay
  exact ⟨b,y,by',db,by omega⟩

theorem lowOfFull (no:¬Eleven A) (da:deg A a=12) (ab:Full A a b):
    deg A b≤10:= by
  by_contra! hi
  have:=(fullTriangle h ab (by omega)).1
  exact no (elevenOfTwelve h ab da (by omega))

def CliqueCase (A:M):=∃ a b x y, Full A a b∧Full A a x∧Full A b x ∧
  A a y=1∧A b y=1∧A x y=1∧deg A a=12∧deg A b=10 ∧
  deg A x=9∧deg A y=9

def PathCase (A:M):=∃ a b x y s, Full A a b∧Full A a x∧Full A b x ∧
  Full A b y∧Full A x s∧A a y=1∧A a s=1 ∧
  y≠s∧A x y=0∧A b s=0∧A y s=0 ∧
  deg A a=12∧deg A b=10∧(deg A x=9∨deg A x=10) ∧
  deg A y=12∧deg A s=12∧common A a y=1∧common A a s=1 ∧
  deficit 2 13 A x y=0∧deficit 2 13 A b s=0∧deficit 2 13 A y s=0

theorem coreCases:Eleven A∨CliqueCase A∨PathCase A:= by
  by_cases no:Eleven A
  · exact .inl no
  right
  obtain ⟨b,a,x,ba,bx,ax,degs⟩:=requiredTriangle h
  have ab:=flip h ba
  rcases degs with ⟨db,da⟩|⟨db,da⟩|⟨db,da⟩
  · rcases pivot12 h da ab ax bx with
      ⟨_,y,ay,by',xy⟩|⟨y,s,_,_,ne,ay,as',by',xs,xy,bs,ys,dy,ds,eqs⟩
    · have t:=Basic.k4_deg h ab.1 ax.1 ay bx.1 by' xy
      norm_num at t
      have:=(ranges h).low x
      have:=(ranges h).low y
      exact .inl ⟨a,b,x,y,ab,ax,bx,ay,by',xy,da,db,by omega,by omega⟩
    have:=lowOfFull h no da ax
    have:=(ranges h).low x
    have label (u:V) (au:A a u=1) (t:deg A u + common A a u=13):
        deg A u=12∧common A a u=1:= by
      have:=(ranges h).high u
      have:=h.red_cap _ _ au
      by_cases eq:common A a u=2
      · have:=lowOfFull h no da (b:=u) ⟨au,eq⟩
        omega
      omega
    obtain ⟨ud,uc⟩:=label y ay dy
    obtain ⟨vd,vc⟩:=label s as' ds
    exact .inr ⟨a,b,x,y,s,ab,ax,bx,by',xs,ay,as',ne,xy,bs,ys,da,db,by omega,ud,vd,uc,vc,eqs⟩
  · exact (no ⟨b,a,ba,db,da⟩).elim
  · exact (no (elevenOfTwelve h ab da db)).elim
end

open Basic (pair_excl even_double_sum)
section
variable {A:M} (h:Avoid A)
include h

theorem noClique:¬CliqueCase A:= by
  rintro ⟨a,b,x,y,ab,ax,bx,ay,by',xy,da,db,dx,dy⟩
  have ab':=ab.1
  have ax':=ax.1
  have bx':=bx.1
  have ba:=rev h ab'
  have xa:=rev h ax'
  have ya:=rev h ay
  have xb:=rev h bx'
  have yb:=rev h by'
  have yx:=rev h xy
  have nab:=red_ne h ab'
  have nax:=red_ne h ax'
  have nay:=red_ne h ay
  have nbx:=red_ne h bx'
  have nby:=red_ne h by'
  have nxy:=red_ne h xy
  let f (z:V):=A a z + A b z + A x z + A y z
  let g (z:V):=1 + (if z=a then (2:ℤ) else 0) + (if z=b then 2 else 0) +
    (if z=x then 2 else 0) + (if z=y then 2 else 0)
  have external (z:V) (ne:z≠a) (nb:z≠b) (nx:z≠x) (ny:z≠y):
      f z≤1:= by
    have q1:=pair_excl h ab' ⟨ax',bx'⟩ ⟨ay,by'⟩ (z:=z)
    have q2:=pair_excl h ax' ⟨ab',xb⟩ ⟨ay,xy⟩ (z:=z)
    have q3:=pair_excl h ay ⟨ab',yb⟩ ⟨ax',yx⟩ (z:=z)
    have q4:=pair_excl h bx' ⟨ba,xa⟩ ⟨by',xy⟩ (z:=z)
    have q5:=pair_excl h by' ⟨ba,ya⟩ ⟨bx',yx⟩ (z:=z)
    have q6:=pair_excl h xy ⟨xa,ya⟩ ⟨xb,yb⟩ (z:=z)
    unfold f
    rcases h.binary a z with az|az <;> rcases h.binary b z with bz|bz <;>
      rcases h.binary x z with xz|xz <;> rcases h.binary y z with yz|yz <;>
      first | exact (q1 ⟨az,bz⟩ nxy nx.symm ny.symm).elim |
        exact (q2 ⟨az,xz⟩ nby nb.symm ny.symm).elim | exact (q3 ⟨az,yz⟩ nbx nb.symm nx.symm).elim |
        exact (q4 ⟨bz,xz⟩ nay ne.symm ny.symm).elim | exact (q5 ⟨bz,yz⟩ nax ne.symm nx.symm).elim |
        exact (q6 ⟨xz,yz⟩ nab ne.symm nb.symm).elim | norm_num [az,bz,xz,yz]
  have point (z:V):f z≤g z:= by
    by_cases za:z=a
    · subst z; simp [f,g,h.loopless,ba,xa,ya,nab,nax,nay]
    by_cases zb:z=b
    · subst z; simp [f,g,h.loopless,ab',xb,yb,nab.symm,nbx,nby]
    by_cases zx:z=x
    · subst z; simp [f,g,h.loopless,ax',bx',yx,nax.symm,nbx.symm,nxy]
    by_cases zy:z=y
    · subst z; simp [f,g,h.loopless,ay,by',xy,nay.symm,nby.symm,nxy.symm]
    simpa [g,za,zb,zx,zy] using external z za zb zx zy
  have total:∑ z, f z=∑ z, g z:= by
    unfold f g
    unfold deg at da db dx dy
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,da,db,dx,dy]
    norm_num
  have cover (z:V):=(sum_eq_sum_iff_of_le (s:=univ) (fun u _ => point u)).mp total z (mem_univ _)
  have outside (u:V) (au:A a u=1) (ub:u≠b) (ux:u≠x) (uy:u≠y):
      common A a u=1:= by
    have t:=external u (red_ne h au).symm ub ux uy
    unfold f at t
    have:=h.binary b u
    have:=h.binary x u
    have:=h.binary y u
    have bu:A b u=0:= by omega
    have xu:A x u=0:= by omega
    have yu:A y u=0:= by omega
    have eq:common A a u + common A b u + common A x u + common A y u=deg A u + 2:= by
      unfold common
      rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      simp only [←add_mul]
      change (∑ z, f z * A z u)=_
      simp_rw [cover]
      simp only [g,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,
        ite_true,au,bu,xu,yu]
      have col:∑ z, A z u=deg A u:=sum_congr rfl fun z _ => h.symm _ _
      rw [col]
      ring
    have:=blueBound h ub.symm bu
    have:=blueBound h ux.symm xu
    have:=blueBound h uy.symm yu
    have:=(ranges h).high u
    have:=h.red_cap _ _ au
    have:=sideCap h da au
    omega
  have yy:=(twoPages h ay ab' yb ax' yx nbx).2
  have row (u:V):(∑ z, tri A a u z) =
      A a u + (if u=b then 1 else 0) + (if u=x then 1 else 0) + (if u=y then 1 else 0):= by
    rw [tri_row h]
    by_cases ub:u=b
    · subst u; norm_num [ab.2,ab',nbx,nby]
    by_cases ux:u=x
    · subst u; norm_num [ax.2,ax',nbx.symm,nxy]
    by_cases uy:u=y
    · subst u; norm_num [yy,ay,nby.symm,nxy.symm]
    rcases h.binary a u with e|e
    · simp [ub,ux,uy,e]
    simp [ub,ux,uy,outside u e ub ux uy]
  obtain ⟨k,hk⟩:=even_double_sum (tri A a) (tri_last h a) (fun i => by simp [tri,h.loopless])
  simp_rw [row] at hk
  unfold deg at da
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,da] at hk
  omega

theorem remaining:Eleven A∨PathCase A:=
  (coreCases h).imp_right fun q => q.resolve_left (noClique h)
end

section
variable {A:M} (h:Avoid A) {a b x y s:V}
include h

/-- In the link of a, consider four successive vertices y,b,x,s.
The missing pages on the three edges of this path and the two end
spokes all reduce the available degree sum. -/
theorem crossing (large:10≤deg A a) (ab:Full A a b) (ax:Full A a x) (bx:A b x=1)
    (ay:A a y=1) (by':A b y=1) (ne:x≠y) (bl:A x y=0)
    (as':A a s=1) (xs:A x s=1) (bs:b≠s) (zero:A b s=0):
    A y s=0 ∧
    deg A a + 10 + (2-common A b x) + (2-common A a y) + (2-common A b y) +
      (2-common A a s) + (2-common A x s) + deficit 2 13 A x y + deficit 2 13 A b s +
      deficit 2 13 A y s≤deg A y + deg A s:= by
  have ys:y≠s:= fun e => by subst s; omega
  have pages:redCommon A a b={x,y}:= by
    have:=card_redCommon h a b
    have:=ab.2
    exact Eq.symm (eq_of_subset_of_card_le
      (insert_subset (mem_redCommon.mpr ⟨ax.1,bx⟩)
        (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨ay,by'⟩)))
      (by rw [card_pair ne]; omega))
  have empty:(redNeighbors A x∩redCommon A a b).card=0:= by
    rw [pages,card_eq_zero,eq_empty_iff_forall_notMem]
    simp [h.loopless,bl]
  have area:=triangle_neighborhoods h ab.1 ax.1 bx
  rw [empty,ab.2,ax.2] at area
  norm_num at area
  have r:=budget h ab ax.1 bx ay by' ne bl
  have t:=budget h ax ab.1 (rev h bx) as' xs bs zero
  rw [ax.2] at r
  rw [ab.2,comm h x b] at t
  have c:=crossCharge h (x:=x) (b:=b) ay as'
  have:=deficit_nonnegative h x y
  have:=deficit_nonnegative h b s
  have:=h.red_cap _ _ ay
  have:=h.red_cap _ _ as'
  have:=h.red_cap _ _ by'
  have:=h.red_cap _ _ xs
  have:=h.red_cap _ _ bx
  have yz:A y s=0:=(h.binary y s).resolve_right fun e => by
    have:=h.red_cap _ _ e
    omega
  have near:=blue_pair_red_common (A:=A) 2 13 y s ys yz
  norm_num at near
  exact ⟨yz,by omega⟩

theorem fullLimit (ab:Full A a b):deg A a + deg A b≤23:= by
  by_contra! big
  have:=(fullTriangle h ab (by omega)).1
  omega

def Tall (A:M):=∃ i j, Full A i j∧deg A i=12∧deg A j=11

theorem lowOfTall (no:¬Tall A) (da:deg A a=12) (ab:Full A a b):
    deg A b≤10:= by
  have:=fullLimit h ab
  by_contra! hi
  exact no ⟨a,b,ab,da,by omega⟩

theorem onlyPages (e:Full A a b) (ax:A a x=1) (bx:A b x=1)
    (ay:A a y=1) (by':A b y=1) (ne:x≠y)
    (az:A a z=1) (bz:A b z=1):z=x∨z=y:= by
  by_contra! n
  exact Basic.pair_excl h e.1 ⟨ax,bx⟩ ⟨ay,by'⟩
    ⟨az,bz⟩ ne n.1.symm n.2.symm
end

section
variable {A:M} {a b x y:V} (h:Avoid A)

def rim (A:M) (a:V):=
  univ.filter (fun b => decide (A a b=1∧common A a b=2∧deg A b=11))

theorem memRim:b∈rim A a↔Full A a b∧deg A b=11:= by
  simp [rim,Full,and_assoc]

include h

theorem rimPage (da:deg A a=12) (m:b∈rim A a)
    (ax:A a x=1) (bx:A b x=1):
    x∈rim A a∧Full A b x:= by
  obtain ⟨ab,db⟩:=memRim.mp m
  obtain ⟨y,ne,ay,by',_⟩:=nextPage h ab ax bx
  have blue:=(h.binary x y).resolve_right fun r => by
    have cap:=Basic.k4_deg h ab.1 ax ay bx by' r
    have:=(ranges h).low x
    have:=(ranges h).low y
    norm_num at cap
    omega
  have v:=budget h ab ax bx ay by' ne blue
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A a b x y z
  have:=deficit_nonnegative h x y
  have:=h.red_cap _ _ ax
  have:=h.red_cap _ _ bx
  have:=h.red_cap _ _ ay
  have:=h.red_cap _ _ by'
  have f:Full A a x:=⟨ax,by omega⟩
  have g:Full A b x:=⟨bx,by omega⟩
  have p:=flip h g
  rcases pivot12 h da f ab p with ⟨l,_⟩|⟨s,t,_,nt,_,_,at',_,xt,_,_,_,_,dt,_⟩
  · have:=(ranges h).low x; omega
  have dy:deg A y=11:= by
    have w:=(onlyPages h ab ax bx ay by' ne at' xt.1).resolve_left nt.symm
    subst t; omega
  have j:Full A a y:=⟨ay,by omega⟩
  have k:Full A b y:=⟨by',by omega⟩
  rcases pivot12 h da j ab (flip h k) with ⟨l,_⟩|⟨u,v,_,nv,_,_,av,_,bv,_,_,_,_,dv,_⟩
  · omega
  have w:=(onlyPages h ab ax bx ay by' ne av bv.1).resolve_right nv.symm
  subst v
  exact ⟨memRim.mpr ⟨f,by omega⟩,g⟩

theorem shortPage (da:deg A a=12) (db:deg A b=10)
    (ab:A a b=1) (ax:Full A a x) (bx:A b x=1):deg A x≤10:= by
  have:=fullLimit h ax
  by_contra! hi
  have m:=(rimPage h da (memRim.mpr ⟨ax,by omega⟩) ab (rev h bx)).1
  have:=(memRim.mp m).2
  omega

/-- Two full 12–10 edges cannot flank a one-page 12–12 edge. -/
theorem noBend (da:deg A a=12) (db:deg A b=10) (dy:deg A y=12)
    (ab:Full A a b) (by':Full A b y) (ay:A a y=1) (cy:common A a y=1):
    False:= by
  obtain ⟨x,yx,bx,ax,_⟩:=nextPage h (flip h ab) by'.1 ay
  obtain ⟨u,au,bu,yu,_⟩:=nextPage h by' (rev h ab.1) (rev h ay)
  have blue:A a u=0:=(h.binary a u).resolve_right fun e => by
    have:=(twoPages h ay ab.1 (rev h by'.1) e yu (red_ne h bu)).2
    omega
  have bl:A y x=0:=(h.binary y x).resolve_right fun e => by
    have:=(twoPages h ay ab.1 (rev h by'.1) ax e (red_ne h bx)).2
    omega
  have t:=(crossing h (by omega:10≤deg A b) (flip h ab) by' ay bx ax
    yx bl bu yu au blue).2
  have w:=budget h by' (rev h ab.1) (rev h ay) bu yu au blue
  have v:=budget h (flip h ab) by'.1 ay bx ax yx bl
  rw [comm h b a,ab.2,comm h y a,cy] at w
  rw [by'.2,cy] at v
  have:=h.red_cap _ _ bu
  have:=h.red_cap _ _ yu
  have:=h.red_cap _ _ bx
  have:=h.red_cap _ _ ax
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A b y a u z
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A b a y x z
  have:=deficit_nonnegative h a u
  have:=deficit_nonnegative h y x
  have:=deficit_nonnegative h x u
  have:=shortPage h da db ab.1 (x:=x) ⟨ax,by omega⟩ bx
  have:=shortPage h dy db (rev h by'.1) (x:=u) ⟨yu,by omega⟩ bu
  omega

theorem noPath:¬PathCase A:= by
  rintro ⟨a,b,x,y,s,ab,_,_,by',_,ay,_,_,_,_,_,da,db,_,dy,_,cy,_⟩
  exact noBend h da db dy ab by' ay cy

theorem noTwelveTen (da:deg A a=12) (db:deg A b=10) (ab:Full A a b):False:= by
  obtain ⟨_,x,ax,bx⟩:=fullTriangle h ab (by omega)
  rcases pivot12 h da ab ax bx with ⟨_,y,ay,by',xy⟩|⟨y,s,_,_,_,ay,_,by',_,_,_,_,dy,_⟩
  · have t:=Basic.k4_deg h ab.1 ax.1 ay bx.1 by' xy
    norm_num at t
    have:=(ranges h).low x
    have:=(ranges h).low y
    exact noClique h ⟨a,b,x,y,ab,ax,bx,ay,by',xy,da,db,by omega,by omega⟩
  have:=(ranges h).high y
  have:=h.red_cap _ _ ay
  have:common A a y≠2:= fun c => by
    have:=shortPage h da db ab.1 (x:=y) ⟨ay,c⟩ by'.1
    omega
  exact noBend h da db (by omega) ab by' ay (by omega)

theorem elevenRequired:Eleven A:=(remaining h).resolve_right (noPath h)
end
