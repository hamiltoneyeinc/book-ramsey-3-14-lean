module

public import LeapsInBounds.Proofs.B314.Quad

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Basic.Edge (miss miss_nn)
set_option maxHeartbeats 2500000

section
structure Active (A:M) (a b x:V):Prop where
  ab:Full A a b
  ax:Full A a x
  bx:Full A b x
  da:deg A a=11
  db:deg A b=11
  dx:deg A x=10

variable {A:M} {a b x y s:V} (q:Quiet A)
include q

theorem Quiet.page (ab:Full A a b) (da:deg A a=11) (db:deg A b=11)
    (ax:A a x=1) (bx:A b x=1):deg A x≤10:=
  by_contradiction fun e => q.no ⟨a,b,x,ab,ax,bx,da,db,by omega⟩

theorem Quiet.blue (ab:Full A a b) (da:deg A a=11) (db:deg A b=11)
    (ax:A a x=1) (bx:A b x=1) (ay:A a y=1) (by':A b y=1):
    A x y=0:= by
  apply (q.h.binary x y).resolve_right
  intro xy
  have t:=Basic.k4_deg q.h ab.1 ax ay bx by' xy
  norm_num at t
  have:=(ranges q.h).low x
  have:=(ranges q.h).low y
  exact Quad.impossible q ⟨ab.1,ax,ay,bx,by',xy,da,db,by omega,by omega⟩

theorem Quiet.extend (ab:Full A a b) (da:deg A a=11) (db:deg A b=11)
    (ax:Full A a x) (bx:Full A b x) (ne:x≠y)
    (ay:A a y=1) (by':A b y=1):
    Active A a b y∧(deg A x=10→∃ s, b≠s∧Active A a s x):= by
  have xy:=q.blue ab da db ax.1 bx.1 ay by'
  obtain ⟨s,bs,as',xs,_⟩:=nextPage q.h ax ab.1 (rev q.h bx.1)
  have zero:=(q.h.binary b s).resolve_right fun r => by
    rcases onlyPages q.h ab ax.1 bx.1 ay by' ne as' r with eq|eq
    · exact red_ne q.h xs eq.symm
    subst s; omega
  have d:=(crossing q.h (by omega:10≤deg A a) ab ax bx.1 ay by' ne xy as' xs bs zero).2
  rw [bx.2] at d
  have:=deficit_nonnegative q.h x y
  have:=deficit_nonnegative q.h b s
  have:=deficit_nonnegative q.h y s
  have:=q.h.red_cap _ _ ay
  have:=q.h.red_cap _ _ by'
  have:=q.h.red_cap _ _ as'
  have:=q.h.red_cap _ _ xs
  have:=q.page ab da db ay by'
  have:=(ranges q.h).high s
  have cap:deg A s + common A a s≤13:= by
    by_contra! hi
    have:=q.short (by omega:deg A s=12) (flip q.h (a:=a) ⟨as',by omega⟩)
    omega
  refine ⟨⟨ab,⟨ay,by omega⟩,⟨by',by omega⟩,da,db,by omega⟩,?_⟩
  intro dx
  have f:Full A x s:=⟨xs,by omega⟩
  have ds:deg A s=11:= by
    by_contra h
    have:=q.small (by omega:deg A s=12) (flip q.h f)
    omega
  exact ⟨s,bs,⟨as',by omega⟩,ax,flip q.h f,da,ds,dx⟩

theorem Quiet.active:∃ a b x, Active A a b x:= by
  obtain ⟨a,b,ab,da,db⟩:=elevenRequired q.h
  obtain ⟨_,x,ax,bx⟩:=fullTriangle q.h ab (by omega)
  obtain ⟨y,ne,ay,by',_⟩:=nextPage q.h ab ax.1 bx.1
  exact ⟨a,b,y,(q.extend ab da db ax bx ne ay by').1⟩

theorem Active.across (t:Active A a b x):∃ y, x≠y∧Active A a b y:= by
  obtain ⟨y,ne,ay,by',_⟩:=nextPage q.h t.ab t.ax.1 t.bx.1
  exact ⟨y,ne,(q.extend t.ab t.da t.db t.ax t.bx ne ay by').1⟩

theorem Active.around (t:Active A a b x):∃ s, b≠s∧Active A a s x:= by
  obtain ⟨y,ne,ay,by',_⟩:=nextPage q.h t.ab t.ax.1 t.bx.1
  exact (q.extend t.ab t.da t.db t.ax t.bx ne ay by').2 t.dx
end

section
open Basic.Edge (cross)
variable {A:M} {a b x:V}
def cnt (A:M) (S:Finset V) (z:V):=∑ u∈S, A u z

section
variable (h:Avoid A)
include h
theorem cnt_nonneg (S:Finset V) (z:V):0≤cnt A S z:= by
  apply sum_nonneg
  intro u _
  rcases h.binary u z with e|e <;> omega

theorem cnt_pair {S:Finset V} (sub:S⊆redNeighbors A a)
    (f:Full A a b) {u v:V} (mu:u∈S) (mv:v∈S)
    (bu:A b u=1) (bv:A b v=1) (ne:u≠v):cnt A S b=2:= by
  have eq:∀ z∈S, A z b=(if z=u then 1 else 0) + (if z=v then 1 else 0):= by
    intro z mz
    by_cases zu:z=u
    · subst z; simp [rev h bu,ne]
    by_cases zv:z=v
    · subst z; simp [rev h bv,ne.symm]
    have zb:=(h.binary z b).resolve_right fun r =>
      (onlyPages h f (mem_redNeighbors.mp (sub mu)) bu (mem_redNeighbors.mp (sub mv)) bv ne
        (mem_redNeighbors.mp (sub mz)) (rev h r)).elim zu zv
    simp [zu,zv,zb]
  unfold cnt
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left mu,ite_eq_left mv]
  decide

theorem cnt_flip (H L:Finset V):
    ∑ z∈H, cnt A L z=∑ z∈L, cnt A H z:= by
  unfold cnt
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.symm _ _

theorem cnt_blue (S:Finset V) (a:V):
    ∑ z∈blueNeighbors A a, cnt A S z =
      ∑ v∈S, (deg A v - common A a v - A a v):= by
  unfold cnt
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have eq (z:V):(if z∈blueNeighbors A a then A v z else 0) =
      A v z - A a z * A v z - (if z=a then A a v else 0):= by
    by_cases e:z=a
    · subst z; simp [h.loopless,h.symm v a]
    rcases h.binary a z with u|u <;> simp [Ne.symm e,e,u]
  have s:=sum_congr (s₁:=univ) rfl fun z _ => eq z
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_sub_distrib,
      sum_ite_eq',ite_eq_left (mem_univ _),←cross h] at s
  exact s

theorem cnt_dot (H L:Finset V):
    ∑ z, cnt A H z * cnt A L z=∑ u∈H, ∑ v∈L, common A u v:= by
  simp only [cnt,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp_rw [cross h]

theorem cnt_sq (S:Finset V) (d:ℤ) (lo:10≤d)
    (ds:∀ v∈S, deg A v=d):
    ∑ z, cnt A S z ^ 2≤S.card * ((S.card:ℤ)*(2*d-17) + (17-d)):= by
  have line (u:V) (m:u∈S):∑ v∈S, common A u v≤(S.card:ℤ)*(2*d-17) + (17-d):= by
    have pt (v:V) (n:v∈S):
        common A u v≤2*d-17 + (if v=u then 17-d else 0):= by
      have:=ds u m
      have:=ds v n
      by_cases vu:v=u
      · subst v; rw [selfCommon h,ite_eq_left rfl]; omega
      rw [ite_eq_right vu]
      rcases h.binary u v with e|e
      · have:=blueBound h (Ne.symm vu) e; omega
      have:=h.red_cap _ _ e; omega
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left m] using sum_le_sum pt
  simp_rw [sq]
  rw [cnt_dot h]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum line

end

section
variable (h:Avoid A)
include h
theorem blueCard (a:V):((blueNeighbors A a).card:ℤ)=31 - deg A a:= by
  have line (z:V):ind (blueNeighbors A a) z =
      1 - A a z - (if z=a then 1 else 0):= by
    by_cases za:z=a
    · subst z; simp [ind,h.loopless]
    rcases h.binary a z with e|e <;> simp [ind,za,Ne.symm za,e]
  rw [←sum_ind]
  simp only [line,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  norm_num [deg]
  ring

theorem mixed (H L:Finset V) (dh:∀ u∈H, deg A u=11)
    (dl:∀ v∈L, deg A v=10) (hl:∀ u∈H, cnt A L u=2):
    ∑ z, cnt A H z * cnt A L z≤(H.card:ℤ) * (L.card * 4 - 4:ℤ):= by
  have line (u:V) (m:u∈H):∑ v∈L, common A u v≤(L.card:ℤ)*4-4:= by
    have pt (v:V) (n:v∈L):common A u v≤4 - 2 * A v u:= by
      have:=dh u m
      have:=dl v n
      rcases h.binary u v with e|e
      · have:=blueBound h (by rintro rfl; omega) e
        rw [rev h e]; omega
      have:=h.red_cap _ _ e
      rw [rev h e]; omega
    have p:=sum_le_sum pt
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,
      show (∑ v∈L, A v u)=2 from hl u m] at p
    exact p
  rw [cnt_dot h]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum line

theorem alternating (da:deg A a=11) (H L:Finset V) (pos:0 < H.card)
    (dh:∀ u∈H, deg A u=11) (dl:∀ v∈L, deg A v=10)
    (ah:∀ u∈H, Full A a u) (al:∀ v∈L, Full A a v)
    (hl:∀ u∈H, cnt A L u=2) (lh:∀ v∈L, cnt A H v=2):False:= by
  have eq:=cnt_flip h H L
  rw [sum_congr rfl hl,sum_congr (s₁:=L) rfl lh,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at eq
  have same:L.card=H.card:= by omega
  let m:=(H.card:ℤ)
  let t (z:V):=cnt A H z + 2 * cnt A L z
  have top:∑ z, t z ^ 2≤33*m^2 + 18*m:= by
    have u:=cnt_sq h H 11 (by decide) dh
    have v:=cnt_sq h L 10 (by decide) dl
    have w:=mixed h H L dh dl hl
    rw [same] at v w
    have poly (z:V):t z ^ 2=cnt A H z ^ 2 + 4*(cnt A H z * cnt A L z)
        + 4 * cnt A L z ^ 2:= by unfold t; ring
    simp only [poly,sum_add_distrib,←mul_sum,m]
    linarith only [u,v,w]
  have atA:t a=3*m:= by
    unfold t cnt m
    rw [sum_congr rfl (fun u mu => rev h (ah u mu).1),
      sum_congr (s₁:=L) rfl (fun v mv => rev h (al v mv).1),sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,same]
    ring
  have blue:∑ z∈blueNeighbors A a, t z=22*m:= by
    unfold t m
    rw [sum_add_distrib,←mul_sum,cnt_blue h,cnt_blue h,
      sum_congr rfl (fun u mu => show deg A u - common A a u - A a u=8 by
        rw [dh u mu,(ah u mu).2,(ah u mu).1]; decide),
      sum_congr (s₁:=L) rfl (fun v mv => show deg A v - common A a v - A a v=7 by
        rw [dl v mv,(al v mv).2,(al v mv).1]; decide),
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,same]
    ring
  have pt (z:V):(if z=a then 100*(3*m)^2 else 0) + 1600 * ind H z + 400 * ind L z +
      (if z∈blueNeighbors A a then 220*m*t z - 121*m^2 else 0)≤100 * t z ^ 2:= by
    by_cases hz:z∈H
    · have lz:z∉L:= fun e => by have:=dh z hz; have:=dl z e; omega
      have az:=(ah z hz).1
      have za:=(red_ne h az).symm
      simp [ind,t,hz,lz,hl z hz,mem_blueNeighbors,az,za]
      nlinarith [cnt_nonneg h H z]
    by_cases lz:z∈L
    · have az:=(al z lz).1
      have za:=(red_ne h az).symm
      simp [ind,t,hz,lz,lh z lz,mem_blueNeighbors,az,za]
      nlinarith [cnt_nonneg h L z]
    by_cases za:z=a
    · subst z; simp [ind,hz,lz,atA]
    by_cases bz:z∈blueNeighbors A a
    · simp [ind,hz,lz,za,bz]
      nlinarith [sq_nonneg (10*t z - 11*m)]
    simp [ind,hz,lz,za,bz]; positivity
  have total:=sum_le_sum (s:=univ) fun z _ => pt z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),
    ←mul_sum,←mul_sum,sum_ind,sum_ind,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_sub_distrib,←mul_sum,blue,sum_const,nsmul_eq_mul,blueCard h,da,same,←mul_sum] at total
  have hp:0 < (H.card:ℤ):= by omega
  unfold m at top total
  nlinarith only [total,top,hp]

end

/-- The active neighbors of a high vertex alternate, so the two classes
have equal size. The weight-one and weight-two variance excludes this. -/
theorem tileRequired (h:Avoid A):Tile A:= by
  by_contra no
  have q:Quiet A:=⟨h,no⟩
  obtain ⟨o,u,v,e⟩:=q.active
  classical
  let H:=univ.filter (fun b => ∃ x, Active A o b x)
  let L:=univ.filter (fun x => ∃ b, Active A o b x)
  have hi {b:V}:b∈H↔∃ x, Active A o b x:= by simp [H]
  have lo {x:V}:x∈L↔∃ b, Active A o b x:= by simp [L]
  have ah (u:V) (m:u∈H):=(hi.mp m).choose_spec.ab
  have al (v:V) (m:v∈L):=(lo.mp m).choose_spec.ax
  have hs:H⊆redNeighbors A o:= fun u m => mem_redNeighbors.mpr (ah u m).1
  have ls:L⊆redNeighbors A o:= fun v m => mem_redNeighbors.mpr (al v m).1
  refine alternating h e.da H L (card_pos.mpr ⟨u,hi.mpr ⟨v,e⟩⟩)
    (fun _ m => (hi.mp m).choose_spec.db) (fun _ m => (lo.mp m).choose_spec.dx)
    ah al ?_ ?_
  · intro b m
    obtain ⟨x,g⟩:=hi.mp m
    obtain ⟨y,ne,t⟩:=g.across q
    exact cnt_pair h ls g.ab (lo.mpr ⟨b,g⟩) (lo.mpr ⟨b,t⟩) g.bx.1 t.bx.1 ne
  intro x m
  obtain ⟨b,g⟩:=lo.mp m
  obtain ⟨s,ne,t⟩:=g.around q
  exact cnt_pair h hs g.ax (hi.mpr ⟨x,g⟩) (hi.mpr ⟨x,t⟩) (rev h g.bx.1) (rev h t.bx.1) ne
end

section
/-- Three degree-eleven vertices, with all three edges full. -/
structure Face (A:M) (a b x:V):Prop where
  ab:Full A a b
  ax:Full A a x
  bx:Full A b x
  da:deg A a=11
  db:deg A b=11
  dx:deg A x=11

variable {A:M} {a b x y s:V} (h:Avoid A)

theorem Face.reverse (g:Face A a b x) (h:Avoid A):Face A b a x:=
  ⟨flip h g.ab,g.bx,g.ax,g.db,g.da,g.dx⟩

theorem Face.rotate (g:Face A a b x) (h:Avoid A):Face A b x a:=
  ⟨g.bx,flip h g.ab,flip h g.ax,g.db,g.dx,g.da⟩

include h
theorem pairOther (ab:Full A a b) (ax:Full A a x) (bx:A b x=1)
    (ay:A a y=1) (by':A b y=1) (ne:x≠y) (bl:A x y=0)
    (as':A a s=1) (xs:A x s=1):A b s=0:= by
  apply (h.binary _ _).resolve_right
  intro r
  rcases onlyPages h ab ax.1 bx ay by' ne as' r with eq|eq
  · exact red_ne h xs eq.symm
  subst s; omega

theorem apart11 (da:deg A a=11) (db:deg A b=11) (dx:11≤deg A x)
    (ab:A a b=1) (ax:A a x=1) (bx:A b x=1)
    (ay:A a y=1) (by':A b y=1):A x y=0:= by
  apply (h.binary _ _).resolve_right
  intro xy
  have t:=Basic.k4_deg h ab ax ay bx by' xy
  have:=(ranges h).low y
  norm_num at t
  omega

variable (nt:¬Tall A)
include nt

theorem notTwelve (da:deg A a=11) (ab:Full A a b):deg A b≤11:= by
  have:=(ranges h).high b
  by_contra! hi
  exact nt ⟨b,a,flip h ab,by omega,da⟩

theorem pageCap (da:deg A a=11) (db:deg A b=11) (ab:Full A a b)
    (ax:A a x=1) (bx:A b x=1) (dx:11≤deg A x)
    (ay:A a y=1) (by':A b y=1) (ne:x≠y):
    deg A x=11∧deg A y≤11 ∧
    (common A a x=2∨common A b x=2):= by
  have t:=budget h ab ax bx ay by' ne (apart11 h da db dx ab.1 ax bx ay by')
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A a b x y z
  have:=deficit_nonnegative h x y
  have:=h.red_cap _ _ ax
  have:=h.red_cap _ _ bx
  have:=h.red_cap _ _ ay
  have:=h.red_cap _ _ by'
  have:= fun e => notTwelve h nt da (b:=x) ⟨ax,e⟩
  have:= fun e => notTwelve h nt db (b:=x) ⟨bx,e⟩
  have:= fun e => notTwelve h nt da (b:=y) ⟨ay,e⟩
  have:= fun e => notTwelve h nt db (b:=y) ⟨by',e⟩
  omega

/-- At most one of the opposite pages at a pivot can fail to
give another all-full degree-eleven triangle. -/
theorem fork11 (da:deg A a=11) (db:deg A b=11) (dx:deg A x=11)
    (ab:Full A a b) (ax:Full A a x) (bx:A b x=1)
    (ay:A a y=1) (by':A b y=1) (ne:x≠y)
    (as':A a s=1) (xs:A x s=1) (bs:b≠s):
    A y s=0 ∧
    (Face A a b y∨Face A a x s) ∧
    (common A b x≠2→Face A a b y∧Face A a x s) ∧
    (¬ Face A a b y→deficit 2 13 A x y=0∧deficit 2 13 A b s=0 ∧
      deficit 2 13 A y s=0):= by
  have dy:=(pageCap h nt da db ab ax.1 bx dx.ge ay by' ne).2.1
  have ds:=(pageCap h nt da dx ax ab.1 (rev h bx) db.ge as' xs bs).2.1
  have xy:=apart11 h da db dx.ge ab.1 ax.1 bx ay by'
  have zero:=pairOther h ab ax bx ay by' ne xy as' xs
  obtain ⟨ys,c⟩:=crossing h (by omega:10≤deg A a) ab ax bx ay by' ne xy as' xs bs zero
  have:=deficit_nonnegative h x y
  have:=deficit_nonnegative h b s
  have:=deficit_nonnegative h y s
  have:=h.red_cap _ _ bx
  have:=h.red_cap _ _ ay
  have:=h.red_cap _ _ as'
  have:=h.red_cap _ _ by'
  have:=h.red_cap _ _ xs
  have left:15≤deg A y + common A a y + common A b y→Face A a b y:=
    fun _ => ⟨ab,⟨ay,by omega⟩,⟨by',by omega⟩,da,db,by omega⟩
  have right:15≤deg A s + common A a s + common A x s→Face A a x s:=
    fun _ => ⟨ax,⟨as',by omega⟩,⟨xs,by omega⟩,da,dx,by omega⟩
  refine ⟨ys,?_,fun _ => ⟨left (by omega),right (by omega)⟩,fun no => ?_⟩
  · by_cases t:15≤deg A y + common A a y + common A b y
    · exact .inl (left t)
    exact .inr (right (by omega))
  have:=mt left no
  omega

theorem hasFace (da:deg A a=11) (db:deg A b=11) (dx:deg A x=11)
    (ab:Full A a b) (ax:Full A a x) (bx:A b x=1):∃ u v w, Face A u v w:= by
  obtain ⟨y,ne,ay,by',_⟩:=nextPage h ab ax.1 bx
  obtain ⟨s,bs,as',xs,_⟩:=nextPage h ax ab.1 (rev h bx)
  rcases (fork11 h nt da db dx ab ax bx ay by' ne as' xs bs).2.1 with f|f
  · exact ⟨a,b,y,f⟩
  exact ⟨a,x,s,f⟩

theorem faceRequired:∃ u v w, Face A u v w:= by
  obtain ⟨a,b,x,ab,ax,bx,da,db,dx⟩:=tileRequired h
  obtain ⟨y,ne,ay,by',_⟩:=nextPage h ab ax bx
  obtain ⟨d,_,c|c⟩:=pageCap h nt da db ab ax bx dx ay by' ne
  · exact hasFace h nt da db d ab ⟨ax,c⟩ bx
  exact hasFace h nt db da d (flip h ab) ⟨bx,c⟩ ax
end
