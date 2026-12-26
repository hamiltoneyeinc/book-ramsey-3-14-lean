module
public import LeapsInBounds.Proofs.B314.NineSound
public import LeapsInBounds.Proofs.B314.NineStages
public import LeapsInBounds.Proofs.B314.NineBStages

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Finset Base Short
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f 9 x) (o:Order (blueNeighbors A p) l)

variable {s:List V} (o3:SpareOrder A p f 9 s) {d:List Group}

theorem alive (t:Good A p x l s d) : dead d=false:=by
  apply List.any_eq_false.mpr
  intro g hg
  obtain ⟨_,_,_,_,a⟩:=t g hg
  simpa using List.ne_nil_of_mem a

include h w o o3
theorem assigned (t:Good A p x l s d)
    (hu:u∈blueNeighbors A p) (e:Unique (blueNeighbors A p) x u)
    (fresh:x u∉d.map Prod.fst) :
    Good A p x l s (assign (l.map x) (x u) (realRow A l s u) d):=by
  intro g m
  obtain ⟨⟨q,ys⟩,mem,rfl⟩:=List.mem_map.mp m
  obtain ⟨v,hv,ev,rfl,av⟩:=t _ mem
  exact ⟨_,hv,ev,rfl,List.mem_filter.mpr ⟨av,linked h w o o3 hu hv e ev
    (fun z => fresh (List.mem_map.mpr ⟨_,mem,z.symm⟩))⟩⟩

omit h w o o3 in
theorem sortedGood (g:Good A p x l s d) : Good A p x l s (order d) :=
  fun z m => g z ((List.perm_insertionSort _ _).mem_iff.mp m)

include h w o o3
theorem survives (n:ℕ) (g:Good A p x l s d) (nd:(d.map Prod.fst).Nodup):
    branch (l.map x) n d=false:=by
  induction n generalizing d with
  | zero => exact alive g
  | succ n ih =>
    rcases d with _|⟨⟨t,xs⟩,d⟩
    · rfl
    obtain ⟨u,hu,eu,rfl,au⟩:=g _ List.mem_cons_self
    obtain ⟨fresh,nodup⟩:=List.nodup_cons.mp nd
    have a:=assigned h w o o3 (d:=d) (fun z hz => g z (List.mem_cons_of_mem _ hz)) hu eu fresh
    rw [branch]
    apply List.all_eq_false.mpr
    refine ⟨_,au,?_⟩
    dsimp only
    rw [alive a,ih (sortedGood a) (by
      apply ((List.perm_insertionSort _ _).map Prod.fst).symm.nodup
      simpa only [assign,List.map_map,Function.comp_def] using nodup)]
    decide

omit o o3 in
theorem exclude {r:List ℕ} (e:l.map x=r) (o:Order (blueNeighbors A p) l)
    (key:ℕ) (hit:key∈r) (g:List Group) (pm:g.Perm (paint (reduce r (reduce r (base r)))))
    (head:∃ xs d,g=(key,xs)::d ∧ key∉d.map Prod.fst)
    (done:(stages r g).all fun q => decide (q.map Prod.fst).Nodup && branch r 8 q):False:=by
  obtain ⟨u,hu,eq⟩:=List.mem_map.mp (show key∈l.map x by rwa [e])
  have bu:=(o.mem u).mp hu
  obtain ⟨t,a,b,c⟩:=arrange x (red A u) _ r (show (blueNeighbors A p).val.map x=r by
    rw [←o.same,Multiset.map_coe,e])
  have ot:Order (blueNeighbors A p) t:=⟨a,by
    have d:=congrArg List.length (b.trans e.symm)
    simpa [o.len] using d⟩
  have ord:(Profile.outside A p f 9).val.map (fun _ => (0:ℕ))=([0,0,0]:List ℕ):=by
    rw [Multiset.map_const',show (Profile.outside A p f 9).val.card=3 from w.outsideSize h]
    rfl
  obtain ⟨s,m,k,z⟩:=arrange (fun _ => 0) (red A u) _ [0,0,0] ord
  have os:SpareOrder A p f 9 s:=⟨m,by simpa using congrArg List.length k⟩
  have y:=painted h w os (shrink h w ot (shrink h w ot (start h w ot)))
  rw [b] at y
  have ok:Good A p x t s g:=fun i mi => y i (pm.mem_iff.mp mi)
  obtain ⟨xs,d,rfl,fresh⟩:=head
  obtain ⟨v,hv,ev,fv,av⟩:=ok _ List.mem_cons_self
  change key=x v at fv
  have vu:=ev _ bu (eq.trans fv)
  subst v
  have t1:=sortedGood (assigned h w ot os (d:=d) (fun i mi => ok i (List.mem_cons_of_mem _ mi))
    hv ev (by rwa [←fv]))
  rw [b,←fv] at t1
  have step:=List.all_eq_true.mp done _ (List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨av,show canonical r (realRow A t s u) by rw [canonical,Bool.and_eq_true]; exact ⟨c,z⟩⟩,rfl⟩)
  rw [Bool.and_eq_true,decide_eq_true_eq] at step
  have q:=survives h w ot os 8 t1 step.1
  rw [b,step.2] at q
  contradiction

omit o o3 in
theorem noA (o:Order (blueNeighbors A p) l) (e:l.map x=a9) : False:=by
  apply exclude h w e o 83 (by decide +kernel) aReady (by rw [aReadyEq]) _ aChecked
  exact ⟨(aReady.head?.getD (0,[])).2,aReady.tail,by decide +kernel⟩

omit o o3 in
theorem noB (o:Order (blueNeighbors A p) l) (e:l.map x=b9) : False:=by
  have pm (d:List Group):(swap d).Perm d:=by
    rcases d with _|⟨v,_|⟨z,zs⟩⟩
    · exact .refl _
    · exact .refl _
    exact List.Perm.swap _ _ _
  apply exclude h w e o 166 (by decide +kernel) (swap bReady) (by rw [bReadyEq]; exact pm _) _ bChecked
  exact ⟨((swap bReady).head?.getD (0,[])).2,(swap bReady).tail,by decide +kernel⟩
