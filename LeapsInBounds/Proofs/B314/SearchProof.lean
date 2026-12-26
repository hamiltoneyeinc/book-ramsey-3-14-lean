module
public import LeapsInBounds.Proofs.B314.SearchCredit

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Packed Finset Base Triangle
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A:M} {p:Label} {a b c x y z:V} {l:List V} (h:Avoid A)

include h
theorem cap (ne:x≠a):
    pairOK (bits p {x}) (bits p (redNeighbors A x)) (entry A p a):= by
  simp only [pairOK,entry,beq_iff_eq,test,mem_redNeighbors]
  simp only [bitsMeet,bitsWt]
  have:=card_redNeighbors h x
  have:=card_redNeighbors h a
  have t:=card_redCommon h x a
  unfold redCommon at t
  split
  next e =>
    have:=blueBound h ne (rev h ((h.binary a x).resolve_right e))
    apply decide_eq_true
    omega
  next e =>
    have:=h.red_cap x a (rev h (not_not.mp e))
    apply decide_eq_true
    omega

theorem child {xs:List ℕ} (fresh:x∉l) (mem:bits p (redNeighbors A x)∈xs):
    board A p (x::l)∈next (board A p l) (bits p {x}) xs:= by
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩,rfl⟩
  intro r hr
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
  exact cap h fun e => fresh (e.symm ▸ ha)

theorem isFull (e:full (entry A p a) (entry A p b)):Full A a b∧deg A b=11:= by
  simp only [full,entry,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,test,not_not,
    mem_redNeighbors] at e
  rw [bitsMeet,bitsWt,bitsWt] at e
  have:=card_redNeighbors h b
  have t:=card_redCommon h a b
  unfold redCommon at t
  exact ⟨⟨e.1.2,by omega⟩,by omega⟩

theorem page {u:Page} (m:u∈pages (board A p l)):
    ∃ a∈l, ∃ b∈l, ∃ c∈l, Face A a b c ∧
      u=(entry A p a,entry A p b,entry A p c):= by
  obtain ⟨r,m,k⟩:=List.mem_flatMap.mp m
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp m
  split at k
  · contradiction
  next e =>
    simp only [bne_iff_ne,not_not,entry,bitsWt] at e
    obtain ⟨s,m,k⟩:=List.mem_flatMap.mp k
    obtain ⟨ms,es⟩:=List.mem_filter.mp m
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ms
    obtain ⟨t,tm,rfl⟩:=List.mem_map.mp k
    obtain ⟨mt,et⟩:=List.mem_filter.mp tm
    obtain ⟨mt,at'⟩:=List.mem_filter.mp mt
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp mt
    rw [Bool.and_eq_true] at et
    obtain ⟨ab,db⟩:=isFull h es
    obtain ⟨ac,dc⟩:=isFull h at'
    have:=card_redNeighbors h a
    exact ⟨a,ha,b,hb,c,hc,⟨ab,ac,(isFull h et.2).1,by omega,db,dc⟩,rfl⟩

theorem locate (f:Face A a b c):
    ∃ x, Other A b c a x∧redCommon A b c={a,x} ∧
      other (entry A p a) (entry A p b) (entry A p c)=bits p {x}:= by
  obtain ⟨x,n,bx,cx,e⟩:=nextPage h f.bx (rev h f.ab.1) (rev h f.ax.1)
  refine ⟨x,⟨n,bx,cx⟩,e,?_⟩
  unfold redCommon at e
  simp only [other,entry,bitsMeet,bitsCut,e]
  congr 1
  ext i
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind

theorem locked {a b c y z:V}
    (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y) (ez:Other A a b c z):
    let tax:=taxed (board A p l) (bits p (redNeighbors A a))
      (bits p (redNeighbors A b)) (bits p (redNeighbors A c))
    (tax (bits p {y}) || tax (bits p {z}))→Cover.fee (Cover.mode A a b c x)≤0:= by
  have xy:=Cover.pair h f ex ey
  have zx:=Cover.pair h ((f.rotate h).rotate h) ez ex
  let tax:=taxed (board A p l) (bits p (redNeighbors A a))
    (bits p (redNeighbors A b)) (bits p (redNeighbors A c))
  have ok:(tax (bits p {y}) || tax (bits p {z}))→Cover.fee (Cover.mode A a b c x)≤0:= by
    have pos {i:V} (t:tax (bits p {i})):
        0 < 9 - common A a i - common A b i - common A c i:= by
      unfold tax taxed at t
      split at t
      · contradiction
      next u e =>
        rw [lookup_ok e] at t
        have pair (j:V):((redNeighbors A j∩redNeighbors A i).card:ℤ)=common A j i:=
          card_redCommon h j i
        simpa only [fee,bitsMeet,bitsWt,pair,decide_eq_true_eq] using t
    have yx:=Cover.paid xy.2
    have xz:=Cover.paid zx.2
    dsimp [Cover.mode,Cover.fee] at yx xz ⊢
    intro t
    rw [Bool.or_eq_true] at t
    rcases t with v|v <;> have:=pos v <;> omega
  exact ok

theorem extend (nt:¬Tall A) {limit:ℕ} (lim:Capped A limit) {r:Page}
    (ok:r∈pending (board A p l)):
    ∃ q x, board A q (x::l)∈expand true limit (board A p l) r:= by
  rcases r with ⟨_,_,_⟩
  have m:=List.mem_filter.mp ok
  obtain ⟨a,ha,b,hb,c,hc,f,eq⟩:=page h m.1
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩:=eq
  unfold expand
  obtain ⟨x,ex,_,ix⟩:=locate (p:=p) h f
  have fresh:=m.2
  simp only [tip,ix,fixed_eq,beq_iff_eq,Nat.and_comm (bits p {x}),test,List.mem_toFinset] at fresh
  obtain ⟨q,bq,xq,u⟩:=relabel A p l x
  refine ⟨q,x,?_⟩
  have same:= fun i e => (show entry A p i=entry A q i from
    List.map_inj_left.mp bq i e)
  simp only [bq,same a ha,same b hb,same c hc]
  have idX:other (entry A q a) (entry A q b) (entry A q c)=bits q {x}:= by
    rwa [← same _ ha,← same _ hb,← same _ hc,←xq]
  rw [idX]
  apply child h fresh
  obtain ⟨y',ey',_,iy'⟩:=locate (p:=q) h (f.rotate h)
  obtain ⟨z',ez',_,iz'⟩:=locate (p:=q) h ((f.rotate h).rotate h)
  obtain ⟨v,hv,lv⟩:=lower_ok h q l y'
  obtain ⟨w,hw,lw⟩:=lower_ok h q l z'
  have ub:=bound h lim (show Layout A (a,b,c,x,y',z') from ⟨f,ex,ey',ez'⟩)
  have xy:=Cover.pair h f ex ey'
  have xz:=Cover.pair h ((f.reverse h).rotate h)
    (x:=x) (y:=z') ⟨ex.1,ex.2.2,ex.2.1⟩ ⟨ez'.1,ez'.2.2,ez'.2.1⟩
  obtain ⟨F,roomX,lo,hi⟩:=space h q l x
  rw [iy',iz',lv,lw,roomX,bitsUnion,bitsCut]
  simp only [entry,singleMask]
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · obtain ⟨d,hd,di⟩:=ban_ok (inter_subset_right (s₁:=l.toFinset)) hv hw ub q
    rw [known_eq h,hd,bitsCut,←known_eq h]
    apply tipDomain h nt f ex ey' ez' ha hb hc u
    · intro t
      rw [Bool.and_eq_true] at t
      exact locked h f ex ey' ez' t.2
    · intro i hi
      obtain ⟨r,n⟩:=mem_sdiff.mp hi
      have xi:=mem_redNeighbors.mp r
      have ny:i≠y':= by rintro rfl; have:=xy.1; omega
      have nz:i≠z':= by rintro rfl; have:=xz.1; omega
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨lo hi,by simp [ny,nz]⟩,disjoint_left.mp di r⟩
    exact fun i e => hi i (mem_sdiff.mp (mem_sdiff.mp e).1).1
  rw [Bool.and_eq_true,Bool.and_eq_true,counted]
  refine ⟨⟨decide_eq_true ((monotone (Subset.refl _) hv hw).trans ub),cost_ok h xy.2⟩,?_⟩
  have k:=cost_ok (p:=q) (l:=l) h xz.2
  cases e:lookup (board A q l) (bits q {z'}) <;> rw [e] at k
  · rfl
  simp only [fits] at k ⊢
  convert k using 1
  simp only [fee]
  congr 2
  omega

theorem capacity (nt:¬Tall A) {n:ℕ} (lim:Capped A n):
    (pending (board A p l)).all (enough n (board A p l)):= by
  apply List.all_eq_true.mpr
  intro r m
  obtain ⟨e,k⟩:=List.mem_filter.mp m
  obtain ⟨a,_,b,_,c,_,f,rfl⟩:=page h e
  obtain ⟨x,ex,_,ix⟩:=locate (p:=p) h f
  obtain ⟨y,ey,_,iy⟩:=locate (p:=p) h (f.rotate h)
  obtain ⟨z,ez,_,iz⟩:=locate (p:=p) h ((f.rotate h).rotate h)
  obtain ⟨v,hv,lv⟩:=lower_ok h p l y
  obtain ⟨w,hw,lw⟩:=lower_ok h p l z
  have ub:=bound h lim (show Layout A (a,b,c,x,y,z) from ⟨f,ex,ey,ez⟩)
  have sub:=inter_subset_right (s₁:=l.toFinset) (s₂:=redNeighbors A x)
  obtain ⟨d,hd,di⟩:=ban_ok sub hv hw ub p
  simp only [tip,ix,fixed_eq,beq_iff_eq,Nat.and_comm (bits p {x}),test,List.mem_toFinset] at k
  obtain ⟨F,roomX,lo',_⟩:=space h p l x
  have xy:=Cover.pair h f ex ey
  have zx:=Cover.pair h ((f.rotate h).rotate h) ez ex
  have lo:redNeighbors A x \ l.toFinset⊆(F \ ({y}∪{z})) \ d:= by
    intro i m
    have r:=(mem_sdiff.mp m).1
    have e:=mem_redNeighbors.mp r
    have ny:i≠y:= by rintro rfl; have:=xy.1; omega
    have nz:i≠z:= by rintro rfl; have:=rev h zx.1; omega
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨lo' m,by simp [ny,nz]⟩,disjoint_left.mp di r⟩
  let R:=l.toFinset∩redNeighbors A x
  let W:=(F \ ({y}∪{z})) \ d
  have subT:redNeighbors A x⊆R∪W:= by
    intro i u
    by_cases q:i∈l.toFinset
    · exact mem_union_left _ (mem_inter.mpr ⟨q,u⟩)
    exact mem_union_right _ (lo (mem_sdiff.mpr ⟨u,q⟩))
  have ok:=locked (p:=p) (l:=l) h f ex ey ez
  obtain ⟨pass,U,hU,eq⟩:=pinned h nt f ex ey ez subT p _ ok
  have g:=f.rotate h
  have hi:=(pageCap h nt g.da g.db g.ab g.ax.1 g.bx.1 g.dx.ge ex.2.1 ex.2.2 ex.1).2.1
  unfold enough
  dsimp only [tip]
  rw [ix,iy,iz,roomX,lv,lw,known_eq h,Bool.and_assoc,Bool.and_eq_true,Bool.and_eq_true]
  simp only [entry,singleMask,hd,counted,bitsUnion,bitsCut]
  refine ⟨⟨decide_eq_true ((monotone sub hv hw).trans ub),pass⟩,?_⟩
  unfold R W at eq
  rw [eq,bitsUnion,bitsCut]
  apply paid h (union_subset sub hU) _ hi k
  intro i m
  have v:=mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨(mem_union.mp (subT v.1)).resolve_left (fun u => v.2 (mem_union_left _ u)),v.2⟩
