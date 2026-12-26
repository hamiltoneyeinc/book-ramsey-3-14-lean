module
public import LeapsInBounds.Proofs.B314.SearchProof

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Packed Finset Base Triangle
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

section
variable {A:M} {p:Label} {a b c x y z:V}

theorem spread_eq {i:ℕ} (e:Column A p a i):
    spread i=bits p (redNeighbors A a):= by
  rw [spread,List.sum_ofFn,bits,pack,←sum_filter]
  congr 1
  ext j
  rw [mem_filter,atSlot,mem_redNeighbors,e,readBit]
  cases i.testBit j.val <;> simp

theorem anchor (h:Avoid A) (f:Face A a b c) (ex:Other A b c a x)
    (ey:Other A c a b y):
    bits p (redNeighbors A b) &&& bits p (redNeighbors A c) &&& bits p (redNeighbors A y) =
      bits p {a} ∧
    cut (bits p (redNeighbors A b) &&& bits p (redNeighbors A c)) (bits p (redNeighbors A y)) =
      bits p {x}:= by
  have pair:redNeighbors A b∩redNeighbors A c={a,x}:= by
    ext i
    rw [mem_inter,mem_redNeighbors,mem_redNeighbors,mem_insert,mem_singleton]
    refine ⟨fun e => onlyPages h f.bx (rev h f.ab.1) (rev h f.ax.1) ex.2.1 ex.2.2 ex.1 e.1 e.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨rev h f.ab.1,rev h f.ax.1⟩
    exact ex.2
  have ya:=rev h ey.2.2
  have yx:=rev h (Cover.pair h f ex ey).1
  rw [bitsMeet,bitsMeet,bitsCut,pair]
  constructor <;> congr 1 <;> ext i <;>
    by_cases ia:i=a <;> by_cases ix:i=x <;> simp [ia,ix,mem_redNeighbors,ya,yx] <;> grind

theorem init (h:Avoid A) {k:Key} (t:Layout A (a,b,c,x,y,z))
    (m:Matches A (a,b,c,x,y,z) k):∃ q, root k=board A q [a,b,c,x,y,z]:= by
  rcases k with ⟨i,j,o,u,v,w⟩
  obtain ⟨p,ha,hb,hc,hx,hy,hz⟩:=m
  obtain ⟨f,ex,ey,ez⟩:=t
  obtain ⟨aa,xx⟩:=anchor (p:=p) h f ex ey
  obtain ⟨bb,yy⟩:=anchor (p:=p) h (f.rotate h) ey ez
  obtain ⟨cc,zz⟩:=anchor (p:=p) h ((f.rotate h).rotate h) ez ex
  exact ⟨p,by rw [root,spread_eq ha,spread_eq hb,spread_eq hc,spread_eq hx,spread_eq hy,
    spread_eq hz,start,aa,bb,cc,xx,yy,zz]; rfl⟩
end

section
variable {A:M} {r t:Six} {p q:Label} {x:V} {l:List V}

theorem upper_ok (h:Avoid A) (p:Label) (l:List V) (x:V):
    ∃ f, redNeighbors A x⊆f∧upper (board A p l) (bits p {x})=bits p f:= by
  unfold upper
  cases e:lookup (board A p l) (bits p {x}) with
  | some u => exact ⟨_,Subset.refl _,lookup_ok e⟩
  | none =>
    obtain ⟨f,w,lo,_⟩:=space h p l x
    simp only [Option.getD,known_eq h,w,bitsUnion]
    refine ⟨_,?_,rfl⟩
    intro i hi
    by_cases v:i∈l.toFinset
    · exact mem_union_left _ (mem_inter.mpr ⟨v,hi⟩)
    exact mem_union_right _ (lo (mem_sdiff.mpr ⟨hi,v⟩))

theorem bins_le (g:Finset V) {u v w d e f:Finset V}
    (hu:u⊆d) (hv:v⊆e) (hw:w⊆f):
    under (bins (bits p g) (bits p u) (bits p v) (bits p w))
      (bins (bits q g) (bits q d) (bits q e) (bits q f)):= by
  simp only [bins,List.map_cons,List.map_nil,bitsUnion,bitsMeet,bitsWt,under,
    Bool.and_eq_true,decide_eq_true_eq]
  have c {x y:Finset V} (t:x⊆y):(g∩x).card≤(g∩y).card:=
    card_le_card (inter_subset_inter (Subset.refl _) t)
  exact ⟨c hu,c hv,c hw,c (union_subset_union hu hv),c (union_subset_union hu hw),
    c (union_subset_union hv hw),c (union_subset_union (union_subset_union hu hv) hw),
    c (inter_subset_inter hu hv),c (inter_subset_inter hu hw),c (inter_subset_inter hv hw),
    c (inter_subset_inter (inter_subset_inter hu hv) hw),trivial⟩

theorem shape_le (a b c:Finset V) {u v w d e f:Finset V}
    (hu:u⊆d) (hv:v⊆e) (hw:w⊆f):
    within (shape (bits p a,bits p b,bits p c,bits p u,bits p v,bits p w))
      (shape (bits q a,bits q b,bits q c,bits q d,bits q e,bits q f)):= by
  unfold shape within
  rw [everything p] -- convert the last group separately for each labeling
  have eq:bits p univ=bits q univ:=(everything p).symm.trans (everything q)
  simp only [bitsUnion,bitsCut,Bool.and_eq_true]
  refine ⟨⟨⟨bins_le _ hu hv hw,bins_le _ hu hv hw⟩,bins_le _ hu hv hw⟩,?_⟩
  rw [eq,bitsCut]
  exact bins_le _ hu hv hw

def actual (A:M) (p:Label):Six→Key
  | (a,b,c,x,y,z) =>
    let f:=fun i => bits p (redNeighbors A i)
    (f a,f b,f c,f x,f y,f z)

theorem represented (h:Avoid A) (nt:¬Tall A) (best:Ranked A (priority A) r)
    (hr:priority A r<36) (lt:Layout A t):
    ∃ q, shape (actual A q t)∈projections (priority A r):= by
  obtain ⟨s,o,i,hi,m⟩:=layoutCover h nt lt
  have ls:Layout A s:= by
    have rot {a b c x y z} (l:Layout A (a,b,c,x,y,z)):Layout A (b,c,a,y,z,x):=
      ⟨l.1.rotate h,l.2.2.1,l.2.2.2,l.2.1⟩
    rcases t with ⟨a,b,c,x,y,z⟩
    obtain ⟨f,u,v,w⟩:=lt
    have t':Layout A (a,b,c,x,y,z):=⟨f,u,v,w⟩
    have flip:Layout A (b,a,c,y,x,z):=⟨f.reverse h,⟨v.1,v.2.2,v.2.1⟩,
      ⟨u.1,u.2.2,u.2.1⟩,⟨w.1,w.2.2,w.2.1⟩⟩
    simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at o
    rcases o with rfl|rfl|rfl|rfl|rfl|rfl
    · exact t'
    · exact rot t'
    · exact rot (rot t')
    · exact flip
    · exact rot flip
    exact rot (rot flip)
  have ub:=priorityBound best hr ls hi m
  have key {u:Key} (e:Matches A s u):∃ q, widen u=actual A q s:= by
    rcases s with ⟨a,b,c,x,y,z⟩
    rcases u with ⟨i,j,k,l,m,n⟩
    obtain ⟨q,a',b',c',x',y',z'⟩:=e
    exact ⟨q,by rw [widen,spread_eq a',spread_eq b',spread_eq c',spread_eq x',
      spread_eq y',spread_eq z']; rfl⟩
  obtain ⟨q,eq⟩:=key m
  refine ⟨q,List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
    decide_eq_true ub⟩,List.mem_map.mpr ⟨_,?_,rfl⟩⟩⟩
  rw [eq]
  rcases t with ⟨a,b,c,x,y,z⟩
  simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at o
  rcases o with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [actual,turns]

theorem joint_ok (h:Avoid A) (nt:¬Tall A) (best:Ranked A (priority A) r)
    (hr:priority A r<36) {u:Page} (m:u∈pages (board A p l)):
    joint (priority A r) (board A p l) u:= by
  obtain ⟨a,_,b,_,c,_,f,rfl⟩:=page h m
  obtain ⟨x,ex,_,ix⟩:=locate (p:=p) h f
  obtain ⟨y,ey,_,iy⟩:=locate (p:=p) h (f.rotate h)
  obtain ⟨z,ez,_,iz⟩:=locate (p:=p) h ((f.rotate h).rotate h)
  obtain ⟨q,v⟩:=represented h nt best hr (show Layout A (a,b,c,x,y,z) from ⟨f,ex,ey,ez⟩)
  obtain ⟨_,hx,ux⟩:=upper_ok h p l x
  obtain ⟨_,hy,uy⟩:=upper_ok h p l y
  obtain ⟨_,hz,uz⟩:=upper_ok h p l z
  obtain ⟨_,dx,lx⟩:=lower_ok h p l x
  obtain ⟨_,dy,ly⟩:=lower_ok h p l y
  obtain ⟨_,dz,lz⟩:=lower_ok h p l z
  refine List.any_eq_true.mpr ⟨_,v,?_⟩
  simp only [sample,ix,iy,iz,ux,uy,uz,lx,ly,lz,actual,Bool.and_eq_true]
  simp only [entry]
  exact ⟨shape_le _ _ _ dx dy dz,shape_le _ _ _ hx hy hz⟩
end
