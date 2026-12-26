module
public import LeapsInBounds.Proofs.B314.SearchModes

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Packed Finset Base Triangle
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
section
variable {A:M} {p:Label} {a b c x y z:V} {l:List V} {limit:ℕ}

def Capped (A:M) (limit:ℕ):=∀ t, Layout A t→ score A t≤limit
def one (A:M) (a b c:V):=single A a b c∪single A b c a∪single A c a b
def total (g x y z:Finset V):=(g∩(x∩y)).card + (g∩(y∩z)).card + (g∩(z∩x)).card

theorem lookup_ok {u:ℕ} (e:lookup (board A p l) (bits p {x})=some u):
    u=bits p (redNeighbors A x):= by
  obtain ⟨r,k,rfl⟩:=Option.map_eq_some_iff.mp e
  have t:=List.find?_some k
  obtain ⟨a,_,eq⟩:=List.mem_map.mp (List.mem_of_find?_eq_some k)
  subst r
  have b:bits p {a}=bits p {x}:=beq_iff_eq.mp t
  have ne:a=x:= by
    by_contra v
    have:=(test (p:=p) (s:={a}) (x:=x)).mpr (by simp [Ne.symm v])
    rw [b,test] at this
    simp at this
  subst a
  rfl

theorem lower_ok (h:Avoid A) (p:Label) (l:List V) (x:V):
    ∃ r⊆redNeighbors A x, lower (board A p l) (bits p {x})=bits p r:= by
  unfold lower
  cases e:lookup (board A p l) (bits p {x}) with
  | none => exact ⟨_,inter_subset_right,known_eq h⟩
  | some u => exact ⟨_,Subset.refl _,lookup_ok e⟩

theorem counted (g x y z:Finset V):
    common3 (bits p g) (bits p x) (bits p y) (bits p z)=total g x y z:= by
  simp only [common3,total,bitsMeet,bitsWt]

theorem singleMask (a b c:V):
    singles (bits p (redNeighbors A a)) (bits p (redNeighbors A b)) (bits p (redNeighbors A c)) =
      bits p (one A a b c):= by simp only [one,single,singles,bitsUnion,bitsCut]

theorem bound (h:Avoid A) (lim:Capped A limit) (t:Layout A (a,b,c,x,y,z)):
    total (one A a b c) (redNeighbors A x) (redNeighbors A y) (redNeighbors A z)≤limit:= by
  let G:=one A a b c
  have hit (u v:V):((G∩(redNeighbors A u∩redNeighbors A v)).card:ℤ) =
      ∑ i∈G, A u i * A v i:= by
    rw [show G∩(redNeighbors A u∩redNeighbors A v)=G.filter (fun i =>
      A u i=1∧A v i=1) by ext; simp [mem_redNeighbors],←sum_boole]
    apply sum_congr rfl
    intro i _
    rcases h.binary u i with e|e <;> rcases h.binary v i with f|f <;> simp [e,f]
  have sg:(univ.filter fun i => A a i + A b i + A c i=1)=G:= by
    ext i
    rcases h.binary a i with u|u <;> rcases h.binary b i with v|v <;>
      rcases h.binary c i with w|w <;> norm_num [G,one,single,mem_redNeighbors,u,v,w]
  have le:=lim _ t
  rw [score,←sum_filter,sg,sum_add_distrib,sum_add_distrib,←hit,←hit,←hit] at le
  exact_mod_cast le

theorem monotone {g u v w U V W:Finset B314.V} (hu:u⊆U) (hv:v⊆V) (hw:w⊆W):
    total g u v w≤total g U V W:=
  Nat.add_le_add (Nat.add_le_add (card_le_card (inter_subset_inter (Subset.refl _) (inter_subset_inter hu hv)))
    (card_le_card (inter_subset_inter (Subset.refl _) (inter_subset_inter hv hw))))
    (card_le_card (inter_subset_inter (Subset.refl _) (inter_subset_inter hw hu)))

theorem ban_ok {g u v w U V W:Finset B314.V} (hu:u⊆U) (hv:v⊆V) (hw:w⊆W)
    (b:total g U V W≤limit) (p:Label):
    ∃ d, ban limit (bits p g) (bits p u) (bits p v) (bits p w)=bits p d∧Disjoint U d:= by
  rw [ban,counted,bitsUnion,bitsMeet,bitsCut]
  split
  next e =>
    have eq:=beq_iff_eq.mp e
    have le:= fun {i j I J:Finset B314.V} (a:i⊆I) (b:j⊆J) =>
      card_le_card (inter_subset_inter (Subset.refl g) (inter_subset_inter a b))
    have:=le hu hv
    have:=le hv hw
    have:=le hw hu
    unfold total at eq b
    have L:=eq_of_subset_of_card_le (inter_subset_inter (Subset.refl g) (inter_subset_inter hu hv)) (by omega)
    have R:=eq_of_subset_of_card_le (inter_subset_inter (Subset.refl g) (inter_subset_inter hw hu)) (by omega)
    refine ⟨_,rfl,disjoint_left.mpr ?_⟩
    intro i hi m
    obtain ⟨h,n⟩:=mem_sdiff.mp m
    obtain ⟨a,t⟩:=mem_inter.mp h
    apply n
    rcases mem_union.mp t with l|r
    · have k:i∈g∩(U∩V):=mem_inter.mpr ⟨a,mem_inter.mpr ⟨hi,hv l⟩⟩
      rw [←L] at k
      exact (mem_inter.mp (mem_inter.mp k).2).1
    have k:i∈g∩(W∩U):=mem_inter.mpr ⟨a,mem_inter.mpr ⟨hw r,hi⟩⟩
    rw [←R] at k
    exact (mem_inter.mp (mem_inter.mp k).2).2
  exact ⟨∅,((bitsZero _).mpr rfl).symm,disjoint_empty_right _⟩

theorem cost_ok (h:Avoid A) (e:Cover.fits (Cover.mode A a b c x) (Cover.mode A b c a y)
    (common A x y - 1)):
    fits (bits p (redNeighbors A a)) (bits p (redNeighbors A b)) (bits p (redNeighbors A c))
      (bits p (redNeighbors A x)) (lookup (board A p l) (bits p {y})):= by
  cases k:lookup (board A p l) (bits p {y}) with
  | none => rfl
  | some u =>
    rw [lookup_ok k]
    have pair (i j:V):((redNeighbors A i∩redNeighbors A j).card:ℤ)=common A i j:=
      card_redCommon h i j
    simp only [fits,fee,bitsMeet,bitsWt,pair,card_redNeighbors h]
    dsimp [Cover.fits,Cover.mode,Cover.fee] at e
    rw [Bool.and_eq_true] at e
    have:=of_decide_eq_true e.2
    apply decide_eq_true
    omega
end

section
variable {A:M} {p:Label} {x:V} {l:List V} (h:Avoid A)
include h

theorem space (p:Label) (l:List V) (x:V):
    ∃ f, room (board A p l) (bits p {x})=bits p f∧redNeighbors A x \ l.toFinset⊆f ∧
      ∀ i∈f, i∉insert x l.toFinset:= by
  let r:=l.toFinset∩redNeighbors A x
  have cap (s:List V):∃ t, removeFull (board A p s) (bits p {x}) (bits p r)=bits p t ∧
      Disjoint (redNeighbors A x \ l.toFinset) t:= by
    induction s with
    | nil => exact ⟨∅,((bitsZero _).mpr rfl).symm,disjoint_empty_right _⟩
    | cons a s ih =>
      obtain ⟨t,e,d⟩:=ih
      simp only [board,removeFull] at e ⊢
      rw [List.map_cons,List.foldr_cons,e]
      split
      next k =>
        simp only [entry,Bool.and_eq_true,bne_iff_ne,ne_eq,test,not_not,mem_redNeighbors,beq_iff_eq] at k
        rw [bitsMeet,bitsWt] at k
        have b:=h.red_cap x a (rev h k.1)
        have c:=card_redCommon h x a
        unfold redCommon at c
        have eq:=eq_of_subset_of_card_le
          (inter_subset_inter (show r⊆redNeighbors A x from inter_subset_right) (Subset.refl (redNeighbors A a)))
          (by omega)
        refine ⟨_,bitsUnion (p:=p) (redNeighbors A a) t,disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,d⟩⟩
        intro i m n
        have w:=mem_inter.mpr ⟨(mem_sdiff.mp m).1,n⟩
        rw [←eq] at w
        exact (mem_sdiff.mp m).2 (mem_inter.mp (mem_inter.mp w).1).1
      exact ⟨t,rfl,d⟩
  obtain ⟨t,e,d⟩:=cap l
  rw [room,known_eq h,e,available,fixed_eq,everything p,bitsUnion,bitsCut,bitsCut]
  refine ⟨_,rfl,?_,?_⟩
  · intro i hi
    obtain ⟨v,w⟩:=mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨by simp [w,(red_ne h (mem_redNeighbors.mp v)).symm],disjoint_left.mp d hi⟩
  simp
  exact fun _ a b _ => ⟨a,b⟩

theorem cover_ok (p:Label) {r:Finset V} (sub:r⊆redNeighbors A x)
    (s:List V) (f:Finset V):
    ((redNeighbors A x \ r)∩f).card≤cover (bits p {x}) (bits p r) (board A p s) (bits p f):= by
  induction s generalizing f with
  | nil =>
    rw [show board A p []=[] by rfl,cover,bitsWt]
    exact card_le_card inter_subset_right
  | cons a s ih =>
    rw [show board A p (a::s)=entry A p a :: board A p s by rfl,cover]
    simp only [entry]
    have cond {p:Prop} [Decidable p] {x y z:ℕ} (a:p→ x≤y) (b:x≤z):
        x≤ if p then y else z:= by split <;> first | assumption | exact a (by assumption)
    apply cond
    · intro e
      refine le_min (ih _) ?_
      simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,test,not_not,mem_redNeighbors] at e
      rw [bitsCut,bitsMeet,bitsWt]
      let y:=redNeighbors A a
      let g:=redNeighbors A x \ r
      have b:(g∩y).card≤2 - (r∩y).card:= by
        have k:=h.red_cap _ _ (rev h e.1.1)
        have t:((redNeighbors A x∩y).card:ℤ)≤2:=(card_redCommon h x a).trans_le k
        have di:Disjoint (g∩y) (r∩y):=disjoint_left.mpr fun _ m n =>
          (mem_sdiff.mp (mem_inter.mp m).1).2 (mem_inter.mp n).1
        have v:=card_le_card (union_subset (inter_subset_inter (show g⊆redNeighbors A x from sdiff_subset) (Subset.refl y))
          (inter_subset_inter sub (Subset.refl y)))
        rw [card_union_of_disjoint di] at v
        omega
      have c:g∩f⊆(g∩y)∪(g∩(f \ y)):= by
        intro j m
        obtain ⟨u,v⟩:=mem_inter.mp m
        by_cases k:j∈y
        · exact mem_union_left _ (mem_inter.mpr ⟨u,k⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨u,mem_sdiff.mpr ⟨v,k⟩⟩)
      exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add b (ih _)))
    exact ih _

theorem paid {f r:Finset V} (sub:r⊆redNeighbors A x)
    (low:redNeighbors A x \ r⊆f) (hi:deg A x≤11) (fresh:x∉l):
    ((board A p l).all fun u => u.2 &&& bits p {x} == 0 || wt (bits p r &&& u.2)≤2) &&
      credit (board A p l) (bits p {x}) (bits p r) (bits p f):= by
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro u m
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp m
    simp only [entry,Bool.or_eq_true,beq_iff_eq,test,mem_redNeighbors]
    simp only [bitsMeet,bitsWt]
    by_cases v:A a x=1
    · have:=h.red_cap _ _ (rev h v)
      have e:=card_redCommon h x a
      unfold redCommon at e
      have:=card_le_card (inter_subset_inter sub (Subset.refl (redNeighbors A a)))
      exact .inr (decide_eq_true (by omega))
    exact .inl v
  have pay (s:Finset V):=(card_le_card (show (redNeighbors A x \ r) \ s ⊆
      (redNeighbors A x \ r)∩(f \ s) from fun _ m =>
        mem_inter.mpr ⟨(mem_sdiff.mp m).1,sdiff_subset_sdiff low (Subset.refl s) m⟩)).trans
        (cover_ok h p sub l _)
  have blue {a:V} (ha:a∈l) (e:bits p (redNeighbors A a) &&& bits p {x} == 0):
      x≠a∧A x a=0:= by
    rw [beq_iff_eq,test,mem_redNeighbors] at e
    exact ⟨fun q => fresh (q.symm ▸ ha),rev h ((h.binary _ _).resolve_right e)⟩
  apply List.all_eq_true.mpr
  intro u m
  obtain ⟨mu,eu⟩:=List.mem_filter.mp m
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp mu
  obtain ⟨n,b⟩:=blue ha eu
  rw [Bool.and_eq_true]
  constructor
  · have:=residual h n b r sub
    have:=pay (redNeighbors A a)
    have:=card_redNeighbors h a
    rw [Bool.or_eq_true]
    right
    simp only [entry,bitsCut,bitsWt]
    apply decide_eq_true
    omega
  rw [Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro v m
  obtain ⟨mv,ev⟩:=List.mem_filter.mp m
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp mv
  obtain ⟨k,d⟩:=blue hc ev
  have:=pairOutside h r sub n b k d hi
  have:=pay (redNeighbors A a∪redNeighbors A c)
  have:=card_redNeighbors h a
  have:=card_redNeighbors h c
  rw [Bool.or_eq_true]
  right
  simp only [entry,bitsUnion,bitsCut,bitsWt]
  apply decide_eq_true
  omega

omit h in
theorem reserve_ok {R T G:Finset V} (p:Label) (sub:R⊆T)
    {n:ℕ} (req:n≤(G∩R).card):
    n≤wt (bits p T &&& bits p G) ∧
    ∃ U⊆R, reserve (bits p T) (bits p G) n=bits p U:= by
  rw [inter_comm] at req
  have t:=hall (R∩G) (T∩G) id Function.injective_id
    (fun _ m => inter_subset_inter sub (Subset.refl _) m)
  rw [reserve,bitsMeet,bitsWt]
  refine ⟨req.trans t.1,?_⟩
  split
  next b =>
    refine ⟨_,?_,rfl⟩
    intro i hi
    by_contra v
    exact t.2 (by omega) i (fun z => v (mem_inter.mp z).1) hi
  exact ⟨∅,empty_subset _,((bitsZero _).mpr rfl).symm⟩

theorem pinned {a b c y z:V} (nt:¬Tall A)
    (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y) (ez:Other A a b c z)
    {T:Finset V} (sub:redNeighbors A x⊆T) (p:Label) (strict:Bool)
    (ok:strict→Cover.fee (Cover.mode A a b c x)≤0):
    testSlots (bits p T) (bits p (redNeighbors A a)) (bits p (redNeighbors A b))
      (bits p (redNeighbors A c)) strict ∧
    ∃ U⊆redNeighbors A x, pins (bits p T) (bits p (redNeighbors A a))
      (bits p (redNeighbors A b)) (bits p (redNeighbors A c)) strict=bits p U:= by
  obtain ⟨u,v⟩:=sizes h nt f ex ey ez
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at v
  obtain ⟨d,D,dD,eD⟩:=reserve_ok (G:=noneOf A a b c) p sub (n:=4) (by omega)
  obtain ⟨a',P,dP,eP⟩:=reserve_ok (G:=single A a b c) p sub (n:= if strict then 3 else 2) (by
    split
    next t => exact (u (ok t)).1.ge
    omega)
  simp only [testSlots,pins,everything p,bitsUnion,bitsCut]
  unfold noneOf at d eD
  unfold single at a' eP
  rw [eD,eP,bitsUnion]
  cases strict with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at a'
    simp only [decide_eq_true d,decide_eq_true a',Bool.not_false,Bool.true_or,Bool.and_self,
      Bool.false_eq_true,↓reduceIte,Nat.or_zero]
    exact ⟨trivial,_,union_subset dD dP,rfl⟩
  | true =>
    simp only [↓reduceIte] at a'
    have t:=u (ok rfl)
    obtain ⟨b',B,dB,eB⟩:=reserve_ok (G:=single A b c a) p sub (n:=1) t.2.1.ge
    obtain ⟨c',C,dC,eC⟩:=reserve_ok (G:=single A c a b) p sub (n:=1) t.2.2.ge
    unfold single at b' c' eB eC
    simp only [decide_eq_true d,decide_eq_true a',decide_eq_true b',decide_eq_true c',Bool.not_true,
      Bool.false_or,Bool.and_self,↓reduceIte,eB,eC,bitsUnion]
    exact ⟨trivial,_,union_subset (union_subset dD dP) (union_subset dB dC),rfl⟩
end
