module
public import LeapsInBounds.Proofs.B314.CensusTable

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle
open LeapsInBounds.Proofs.B314.Base
open Basic.Edge (cross)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace Cover
open Finset
section
def row (A:M):Six→V→Row
  | (a,b,c,x,y,z),i => ((A a i,A b i,A c i),(A x i,A y i,A z i))

theorem place {f g:V→Row} (e:(List.ofFn f).Perm (List.ofFn g)):
    ∃ p:Equiv.Perm V, ∀ i, f (p i)=g i:= by
  have count (k:V→Row) (r:Row):
      (List.ofFn k).count r=Fintype.card {i // k i=r}:= by
    rw [show List.ofFn k=(List.finRange 32).map k by
      rw [← List.ofFn_id,List.map_ofFn]; rfl]
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      List.toFinset_filter,List.toFinset_finRange,Fintype.card_subtype]
    simp
  let eq (r:Row):{i // g i=r} ≃ {i // f i=r}:=
    Fintype.equivOfCardEq (by rw [←count,←count,List.perm_iff_count.mp e r])
  exact ⟨Equiv.ofFiberEquiv eq,Equiv.ofFiberEquiv_map eq⟩

theorem recognized {A:M} {t:Six} {l:List Row}
    (p:(List.ofFn (row A t)).Perm l) (ok:found l):
    ∃ s∈orientations t, Known A s:= by
  obtain ⟨f,hf,r⟩:=List.any_eq_true.mp ok
  obtain ⟨i,hi,hit⟩:=List.any_eq_true.mp r
  rw [Bool.and_eq_true] at hit
  have m:=(p.map (Prod.map f f)).trans (List.isPerm_iff.mp hit.2)
  rw [List.map_ofFn] at m
  have twist:∃ s∈orientations t, row A s=Prod.map f f ∘ row A t:= by
    rcases t with ⟨a,b,c,x,y,z⟩
    simp only [twists,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(a,b,c,x,y,z),by simp [orientations],rfl⟩
    · exact ⟨(b,c,a,y,z,x),by simp [orientations],rfl⟩
    · exact ⟨(c,a,b,z,x,y),by simp [orientations],rfl⟩
    · exact ⟨(b,a,c,y,x,z),by simp [orientations],rfl⟩
    · exact ⟨(a,c,b,x,z,y),by simp [orientations],rfl⟩
    exact ⟨(c,b,a,z,y,x),by simp [orientations],rfl⟩
  obtain ⟨s,o,u⟩:=twist
  rw [←u] at m
  obtain ⟨q,w⟩:=place m
  refine ⟨s,o,i,List.mem_range.mp hi,?_⟩
  rcases s with ⟨a,b,c,x,y,z⟩
  generalize keyAt i=k at w ⊢
  rcases k with ⟨l,m,n,o,v,w'⟩
  simp only [row,read,Prod.mk.injEq] at w
  exact ⟨q,fun j => (w j).1.1,fun j => (w j).1.2.1,fun j => (w j).1.2.2,
    fun j => (w j).2.1,fun j => (w j).2.2.1,fun j => (w j).2.2.2⟩

def hits (u:T→ℤ) (l:List T):=(l.map u).sum

theorem bounds (l:List T) (h:∀ t∈l, t∈digits)
    (u:T→ℤ) (hu:∀ t∈digits, u t=0∨u t=1):
    0≤hits u l∧hits u l≤l.length:= by
  induction l with
  | nil => simp [hits]
  | cons t l ih =>
    have:=ih fun i e => h i (List.mem_cons_of_mem _ e)
    have:=hu t (h _ List.mem_cons_self)
    rw [show hits u (t::l)=u t + hits u l by simp [hits],List.length_cons]
    omega

theorem sorted (l:List T) (h:∀ t∈l, t∈digits)
    (s:l.Pairwise fun a b => code a≤code b) (k:ℕ) (b:∀ t∈l, k≤code t):
    l∈group l.length k (hits X l) (hits Y l) (hits Z l):= by
  induction l generalizing k with
  | nil => simp [hits,group]
  | cons t l ih =>
    have ht:=h t List.mem_cons_self
    have hl:= fun i e => h i (List.mem_cons_of_mem t e)
    have st:=List.pairwise_cons.mp s
    have u:=ih hl st.2 _ st.1
    have hx:=bounds l hl X (by simp [digits,X])
    have hy:=bounds l hl Y (by simp [digits,Y])
    have hz:=bounds l hl Z (by simp [digits,Z])
    have hk:=b t List.mem_cons_self
    rw [List.length_cons,group,List.mem_flatMap]
    refine ⟨t,ht,?_⟩
    simp only [hits,List.map_cons,List.sum_cons,X,Y,Z,add_sub_cancel_left] at *
    rw [ite_eq_left (by simp only [Bool.and_eq_true,decide_eq_true_eq]; exact
      ⟨⟨⟨⟨⟨⟨hk,by omega⟩,by omega⟩,by omega⟩,hx.2⟩,hy.2⟩,hz.2⟩)]
    exact List.mem_map.mpr ⟨l,u,rfl⟩

theorem chooseGroup (l:List T) (h:∀ t∈l, t∈digits):
    ∃ g∈group l.length 0 (hits X l) (hits Y l) (hits Z l), l.Perm g:= by
  let cmp (a b:T):=decide (code a≤code b)
  have p:=List.mergeSort_perm l cmp
  have s:=List.pairwise_mergeSort (le:=cmp)
    (by simp only [cmp,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) l
  simp only [cmp,decide_eq_true_eq] at s
  have m:=sorted _ (fun t e => h t (p.mem_iff.mp e)) s 0 (fun _ _ => Nat.zero_le _)
  unfold hits at *
  rw [p.length_eq,(p.map X).sum_eq,(p.map Y).sum_eq,(p.map Z).sum_eq] at m
  exact ⟨_,m,p.symm⟩
end

section
theorem splitRows (l:List Row)
    (s:∀ t∈l, t.1∈([(1,0,0),(0,1,0),(0,0,1),(0,0,0)]:List T)):
    ∃ a b c d, l.Perm (block (1,0,0) a ++ (block (0,1,0) b ++
      (block (0,0,1) c ++ block (0,0,0) d))):= by
  induction l with
  | nil => exact ⟨[],[],[],[],.refl _⟩
  | cons r l ih =>
    obtain ⟨a,b,c,d,p⟩:=ih fun i e => s i (List.mem_cons_of_mem _ e)
    have h:=s r List.mem_cons_self
    rcases r with ⟨t,u⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨u::a,b,c,d,p.cons _⟩
    · exact ⟨a,u::b,c,d,List.perm_cons_append_cons _ p⟩
    · refine ⟨a,b,u::c,d,?_⟩
      rw [← List.append_assoc]
      rw [← List.append_assoc] at p
      exact List.perm_cons_append_cons _ p
    refine ⟨a,b,c,u::d,?_⟩
    simp only [← List.append_assoc] at p ⊢
    exact List.perm_cons_append_cons _ p

def validGroup (l:List T):=l∈group l.length 0 (hits X l) (hits Y l) (hits Z l)

theorem canonical {l:List Row} (p:∀ t∈l, t.2∈digits)
    (s:∀ t∈l, t.1∈([(1,0,0),(0,1,0),(0,0,1),(0,0,0)]:List T)):
    ∃ a b c d, (base ++ l).Perm (join a b c d) ∧
      validGroup a∧validGroup b∧validGroup c∧validGroup d:= by
  obtain ⟨a,b,c,d,h⟩:=splitRows l s
  have v:= fun t e => p t (h.mem_iff.mpr e)
  simp only [List.mem_append,block,List.mem_map] at v
  have useGroup (g:List T) (ok:∀ t∈g, t∈digits):
      ∃ r, validGroup r∧g.Perm r:= by
    obtain ⟨r,m,q⟩:=chooseGroup g ok
    refine ⟨r,?_,q⟩
    unfold validGroup hits
    rw [←q.length_eq,←(q.map X).sum_eq,←(q.map Y).sum_eq,←(q.map Z).sum_eq]
    exact m
  obtain ⟨a',ha,pa⟩:=useGroup a fun t e => v _ (.inl ⟨t,e,rfl⟩)
  obtain ⟨b',hb,pb⟩:=useGroup b fun t e => v _ (.inr (.inl ⟨t,e,rfl⟩))
  obtain ⟨c',hc,pc⟩:=useGroup c fun t e => v _ (.inr (.inr (.inl ⟨t,e,rfl⟩)))
  obtain ⟨d',hd,pd⟩:=useGroup d fun t e => v _ (.inr (.inr (.inr ⟨t,e,rfl⟩)))
  exact ⟨a',b',c',d',(h.trans ((pa.map _).append ((pb.map _).append
    ((pc.map _).append (pd.map _))))).append_left base,ha,hb,hc,hd⟩

variable {A:M} {a b c x y z:V} (h:Avoid A)
include h

theorem apart (f:Face A a b c) (ex:Other A b c a x):A a x=0:=
  apart11 h f.db f.dx f.da.ge f.bx.1 (rev h f.ab.1) (rev h f.ax.1) ex.2.1 ex.2.2

def mode (A:M) (a b c x:V):Mode:=
  (deg A x,common A b x,common A c x,common A a x)

theorem pair (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y):
    A x y=0∧fits (mode A a b c x) (mode A b c a y) (common A x y - 1):= by
  have g:=f.rotate h
  have ax:=apart h f ex
  have by':=apart h g ey
  have xy:x≠y:= by rintro rfl; have:=ey.2.2; omega
  obtain ⟨yx,w⟩:=fork h (g.rotate h) ey (z:=x) ⟨ex.1,ex.2.2,ex.2.1⟩
  have l:=deficit_nonnegative h y x
  have q:=h.symm x y
  refine ⟨q.trans yx,?_⟩
  dsimp [fits,mode,fee]
  rw [Bool.and_eq_true]
  norm_num [cost,deficit,yx,ax,by',f.da,f.db,ex.1,ey.1,xy.symm,comm h y x] at w l
  constructor <;> apply decide_eq_true <;> omega

theorem arrange (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y)
    (ez:Other A a b c z):
    ∃ u v w d, (List.ofFn (row A (a,b,c,x,y,z))).Perm (join u v w d) ∧
      validGroup u∧validGroup v∧validGroup w∧validGroup d:= by
  let k:=row A (a,b,c,x,y,z)
  have g:=f.rotate h
  have j:=g.rotate h
  have ax:=apart h f ex
  have by':=apart h g ey
  have cz:=apart h j ez
  have xy:=(pair h f ex ey).1
  have yz:=(pair h g ey ez).1
  have zx:=(pair h j ez ex).1
  have fixed:[a,b,c,x,y,z].map k=base:= by
    simp only [k,row,base,List.map_cons,List.map_nil,h.loopless,f.ab.1,f.ax.1,f.bx.1,
      rev h f.ab.1,rev h f.ax.1,rev h f.bx.1,ex.2.1,ex.2.2,ey.2.1,ey.2.2,ez.2.1,ez.2.2,
      rev h ex.2.1,rev h ex.2.2,rev h ey.2.1,rev h ey.2.2,rev h ez.2.1,rev h ez.2.2,
      ax,by',cz,xy,yz,zx,h.symm x a,h.symm y b,h.symm z c,h.symm y x,h.symm z y,h.symm x z]
  have nd:=List.Nodup.of_map k (fixed.symm ▸ (by decide:base.Nodup):
    ([a,b,c,x,y,z].map k).Nodup)
  obtain ⟨r,rp,rs⟩:=List.subperm_iff.mp
    (nd.subperm (l₂:=List.finRange 32) (fun i _ => List.mem_finRange i))
  obtain ⟨l,pl⟩:=rs.exists_perm_append
  have perm:=rp.symm.trans pl
  have dis:=(List.nodup_append.mp (perm.nodup_iff.mp (List.nodup_finRange _))).2.2
  have first (t:Row) (e:t∈l.map k):
      t.1∈([(1,0,0),(0,1,0),(0,0,1),(0,0,0)]:List T):= by
    obtain ⟨i,m,rfl⟩:=List.mem_map.mp e
    have no:i∉[a,b,c,x,y,z]:= fun q => dis i q i m rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    have ab:=onlyPages h f.ab f.ax.1 f.bx.1 ez.2.1 ez.2.2 ez.1 (z:=i)
    have ac:=onlyPages h f.ax f.ab.1 (rev h f.bx.1) ey.2.2 ey.2.1 ey.1 (z:=i)
    have bc:=onlyPages h f.bx (rev h f.ab.1) (rev h f.ax.1) ex.2.1 ex.2.2 ex.1 (z:=i)
    simp only [k,row,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    rcases h.binary a i with u|u <;> rcases h.binary b i with v|v <;>
      rcases h.binary c i with w|w <;> simp [u,v,w]
    · exact (bc v w).elim no.1 no.2.2.2.1
    · exact (ac u w).elim no.2.1 no.2.2.2.2.1
    · exact (ab u v).elim no.2.2.1 no.2.2.2.2.2
    exact (ab u v).elim no.2.2.1 no.2.2.2.2.2
  have last (t:Row) (e:t∈l.map k):t.2∈digits:= by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp e
    rcases h.binary x i with u|u <;> rcases h.binary y i with v|v <;>
      rcases h.binary z i with w|w <;> simp [k,row,digits,u,v,w]
  obtain ⟨u,v,w,d,q,s⟩:=canonical last first
  have m:=perm.map k
  rw [←List.ofFn_id,List.map_ofFn,List.map_append,fixed] at m
  exact ⟨u,v,w,d,m.trans q,s⟩
end

theorem paid {x y:Mode} {s:ℤ} (e:fits x y s):fee x + fee y≤1:= by
  unfold fits at e
  dsimp only at e
  rw [Bool.and_eq_true] at e
  have:=of_decide_eq_true e.1
  have:=of_decide_eq_true e.2
  omega

theorem run {x y z:Mode} {a b c d:List T}
    (hx:x∈options) (hy:y∈options) (hz:z∈options)
    (xy:fits x y (dot X Y a + dot X Y b + dot X Y c + dot X Y d))
    (yz:fits y z (dot Y Z a + dot Y Z b + dot Y Z c + dot Y Z d))
    (zx:fits z x (dot Z X a + dot Z X b + dot Z X c + dot Z X d))
    (ha:a∈group 7 0 (x.2.2.2-2) (y.2.2.1-1) (z.2.1-1))
    (hb:b∈group 7 0 (x.2.1-1) (y.2.2.2-2) (z.2.2.1-1))
    (hc:c∈group 7 0 (x.2.2.1-1) (y.2.1-1) (z.2.2.2-2))
    (hd:d∈group 5 0 (blank x) (blank y) (blank z)):found (join a b c d):= by
  have e:=checked hx hy hz
  have le:fee x + fee y + fee z≤1:= by
    have:=paid xy
    have:=paid yz
    have:=paid zx
    omega
  rw [trial,decide_eq_true le,Bool.not_true,Bool.false_or] at e
  have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp e a ha) b hb) c hc) d hd
  unfold test at t
  dsimp only at t
  simpa only [xy,yz,zx,Bool.and_self,Bool.not_true,Bool.false_or] using t

theorem counts {A:M} (h:Avoid A) (nt:¬Tall A)
    {a b c x y z:V} (f:Face A a b c) (ex:Other A b c a x)
    (ey:Other A c a b y) (ez:Other A a b c z) {u v w d:List T}
    (p:(List.ofFn (row A (a,b,c,x,y,z))).Perm (join u v w d))
    (hu:validGroup u) (hv:validGroup v) (hw:validGroup w) (hd:validGroup d):
    found (join u v w d):= by
  have sum (g:Row→ℤ):=(p.map g).sum_eq
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] at sum
  have la:=sum fun t => t.1.1
  have lb:=sum fun t => t.1.2.1
  have lc:=sum fun t => t.1.2.2
  have dx:=sum fun t => t.2.1
  have dy:=sum fun t => t.2.2.1
  have dz:=sum fun t => t.2.2.2
  have ax:=sum fun t => t.1.1 * t.2.1
  have ay:=sum fun t => t.1.1 * t.2.2.1
  have az:=sum fun t => t.1.1 * t.2.2.2
  have bx:=sum fun t => t.1.2.1 * t.2.1
  have by':=sum fun t => t.1.2.1 * t.2.2.1
  have bz:=sum fun t => t.1.2.1 * t.2.2.2
  have cx:=sum fun t => t.1.2.2 * t.2.1
  have cy:=sum fun t => t.1.2.2 * t.2.2.1
  have cz:=sum fun t => t.1.2.2 * t.2.2.2
  have xy:=sum fun t => t.2.1 * t.2.2.1
  have yz:=sum fun t => t.2.2.1 * t.2.2.2
  have zx:=sum fun t => t.2.2.2 * t.2.1
  have len:=p.length_eq
  simp [row,join,base,block,Function.comp_def,List.map_const',List.sum_replicate,←cross h]
    at la lb lc dx dy dz ax ay az bx by' bz cx cy cz xy yz zx len
  have da:=f.da
  have db:=f.db
  have dc:=f.dx
  unfold deg at da db dc
  have g:=f.rotate h
  have j:=g.rotate h
  have pu:=(pair h f ex ey).2
  have pv:=(pair h g ey ez).2
  have pw:=(pair h j ez ex).2
  apply run (x:=mode A a b c x) (y:=mode A b c a y) (z:=mode A c a b z)
    (modes h nt g ex) (modes h nt j ey) (modes h nt f ez)
  · convert pu using 2
    unfold dot X Y
    omega
  · convert pv using 2
    unfold dot Y Z
    omega
  · convert pw using 2
    unfold dot Z X
    omega
  all_goals unfold validGroup hits X Y Z at hu hv hw hd
  · dsimp [mode]
    convert hu using 2 <;> omega
  · dsimp [mode]
    convert hv using 2 <;> omega
  · dsimp [mode]
    convert hw using 2 <;> omega
  dsimp [mode,blank,fee,deg]
  convert hd using 2 <;> omega

end Cover

theorem layoutCover {A:M} (h:Avoid A) (nt:¬Tall A) {t:Six} (l:Layout A t):
    ∃ s∈orientations t, Known A s:= by
  rcases t with ⟨a,b,c,x,y,z⟩
  obtain ⟨f,ex,ey,ez⟩:=l
  obtain ⟨u,v,w,d,p,hu,hv,hw,hd⟩:=Cover.arrange h f ex ey ez
  exact Cover.recognized p (Cover.counts h nt f ex ey ez p hu hv hw hd)

theorem censusCover {A:M} (h:Avoid A) (nt:¬Tall A) {t:Six} (m:Maximal A t):
    ∃ s∈orientations t, Known A s:=layoutCover h nt m.1
