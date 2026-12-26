module
public import LeapsInBounds.Proofs.B314.NineSearch

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Finset Base Short
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

section
variable {n:ℕ} {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f n x) (o:Order (blueNeighbors A p) l)

theorem arrange (g:V→ℕ) (u:V→Bool) (s:Multiset V) (r:List ℕ)
    (e:s.map g=r) : ∃ t:List V, (t:Multiset V)=s ∧ t.map g=r ∧ sorted r (mask u t)=true:=by
  induction r generalizing s with
  | nil => exact ⟨[],(Multiset.map_eq_zero.mp e).symm,rfl,rfl⟩
  | cons a r ih =>
    have pick:∃ v∈s,g v=a ∧ (∀ z∈s,g z=a→u z=true→u v=true):=by
      by_cases good:∃ z∈s,g z=a ∧ u z=true
      · obtain ⟨v,m,f,b⟩:=good
        exact ⟨v,m,f,fun _ _ _ _ => b⟩
      obtain ⟨v,m,f⟩:=Multiset.mem_map.mp (show a∈s.map g by rw [e]; simp)
      exact ⟨v,m,f,fun z hz h t => (good ⟨z,hz,h,t⟩).elim⟩
    obtain ⟨v,m,f,b⟩:=pick
    obtain ⟨t,c,d,k⟩:=ih (s.erase v) (by
      rw [Multiset.map_erase_of_mem g s m,e,f]
      exact Multiset.erase_cons_head a (r:Multiset ℕ))
    refine ⟨v::t,?_,by simp [d,f],?_⟩
    · change v ::ₘ (t:Multiset V)=s
      rw [c,Multiset.cons_erase m]
    rw [sorted,mask,show (64*mask u t+(u v).toNat)/64=mask u t by cases u v <;> simp; omega,
      k,Bool.and_true]
    by_cases h:u v=true
    · simp [Nat.testBit_zero,h]; omega
    rw [←d]
    cases t with
    | nil => simp
    | cons z t =>
      by_cases t':g z=a
      · have mz:z∈s:=by
          rw [←Multiset.cons_erase m,←c]; simp
        have n:u z=false:=Bool.eq_false_iff.mpr (fun k => h (b _ mz t' k))
        have q: (64 * mask u (z::t) + (u v).toNat).testBit 6 = false:=by
          rw [Nat.testBit_two_pow_mul_add _ (i:=6) (by cases u v <;> decide)]
          simp [mask,Nat.testBit_zero,n]
          omega
        simp [q]
      simp [t']

def SpareOrder (A:M) (p:V) (f:ℕ→V) (n:ℕ) (s:List V):=
  (s:Multiset V)=(Profile.outside A p f n).val ∧ s.length=12-n

include w h
theorem partition (g:V→ℤ) (e:g p=0):
    (∑ z∈Profile.outside A p f n,g z) + (∑ i∈range n,g (f i)) + (∑ z∈blueNeighbors A p,g z)=∑ z,g z:=by
  rw [←sum_image (f:=g) (frame w).2,Profile.outside,sum_sdiff (frame w).1]
  unfold redNeighbors blueNeighbors
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases q:z=p
  · simp [q,e]
  rcases h.binary p z with u|u <;> simp [u,Ne.symm q]

variable {s:List V} (o3:SpareOrder A p f n s)

omit w h in
theorem tint (sz:s.length=3) (a:V→Bool):mask a s∈colours:=by
  obtain ⟨j,k,r,t⟩:∃ j k r,s=[j,k,r]:=by
    rcases s with _|⟨j,_|⟨k,_|⟨r,_|_⟩⟩⟩ <;> simp_all
  rw [t]
  simp only [mask]
  cases a j <;> cases a k <;> cases a r <;> decide

include o3
omit w h in
theorem weight (u:V→Bool) :
    (wt (mask u s):ℤ)=∑ z∈Profile.outside A p f n,((u z).toNat:ℤ):=by
  rw [(small (by rw [o3.2]; omega) u).1,Nat.cast_list_sum,←Multiset.sum_coe,
    ←Multiset.map_coe,←Multiset.map_coe,o3.1,Multiset.map_map]
  rfl

theorem parts (hu:u∈blueNeighbors A p):
    wt (adj A s u)=(actual A p n x l u).2:=by
  have e:=spareMass h w hu
  have a:(wt (adj A s u):ℤ)=∑ z∈Profile.outside A p f n,A u z:=by
    simp only [adj,weight o3,rd h]
  simp only [h.symm u] at a
  unfold actual
  rw [←e,add_sub_cancel_right,←a,Int.toNat_natCast]

include o
omit o3 in
theorem rimCost (hu:u∈blueNeighbors A p) {i:ℕ} (hi:i<n):
    ((digit n (x u) (i+(n-1))+digit n (x u) (i+1)+wt (adj A l u &&& col (l.map x) i):ℕ):ℤ)=
      common A (f i) u:=by
  have:=w.len
  let a:=f (i+(n-1))
  let c:=f (i+1)
  have st:=w.arc.run (i+(n-1))
  rw [show i+(n-1)+1=i+n by omega,w.arc.period,show i+(n-1)+2=i+1+n by omega,w.arc.period] at st
  have ps:redCommon A p (f i)={a,c}:=by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨r,t⟩:=mem_redCommon.mp hz
      simpa only [mem_insert,mem_singleton] using onlyPages h st.1.pq st.1.py.1
        st.1.qy.1 st.2.2.1 st.2.2.2 st.2.1 r t
    rw [card_pair (show a≠c from st.2.1)]
    have:=card_redCommon h p (f i)
    have:=st.1.pq.2
    omega
  have eq:(∑ z∈redCommon A p (f i),A u z) +
      (∑ z∈blueNeighbors A p,A u z*A (f i) z)=common A (f i) u:=by
    rw [show redCommon A p (f i)=univ.filter (fun z => A p z=1 ∧ A (f i) z=1) by ext; simp,
      Basic.Edge.cross h,blueNeighbors,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases q:z=p
    · subst z; simp [rev h (mem_blueNeighbors.mp hu).2]
    rcases h.binary p z with y|y <;> rcases h.binary (f i) z with t|t <;> simp [y,t,Ne.symm q]
  rw [ps,sum_pair (show a≠c from st.2.1),h.symm u a,h.symm u c] at eq
  rw [Nat.cast_add,Nat.cast_add,dig w hu,dig w hu,column w o hi,inter h o]
  exact eq

theorem both (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p):
    (dot n (x u) (x v):ℤ)+wt (adj A l u &&& adj A l v)+wt (adj A s u &&& adj A s v)=common A u v:=by
  have a:(wt (adj A s u &&& adj A s v):ℤ)=∑ z∈Profile.outside A p f n,A u z*A v z:=by
    rw [adj,adj,meet,weight o3]
    apply sum_congr rfl
    intro z _
    rw [←rd h u,←rd h v]
    cases red A u z <;> cases red A v z <;> decide
  rw [a,inter h o,prod w hu hv,Basic.Edge.cross h]
  have t:=partition h w (fun z => A u z*A v z) (by simp [rev h (mem_blueNeighbors.mp hu).2])
  simp only [h.symm u,h.symm v] at t ⊢
  linarith only [t]

end

section
variable {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f 9 x) (o:Order (blueNeighbors A p) l)

open Arc
include h w o
theorem clear (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) (e:A u v=1)
    {i:ℕ} (hi:i<9) (m:mark 9 (x u) i) :
    avoid i (x u) (x v) (wt (adj A l u)+(actual A p 9 x l u).2)=false:=by
  by_contra! no
  simp only [Bool.not_eq_false,avoid,dangerous,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at no
  obtain ⟨⟨d,k⟩,fail⟩:=no
  have t:=w.arc.unionBound h hu hv
  have sym (y:V) (j:ℕ):A y (f j)=A (f j) y:=h.symm _ _
  simp only [reach,sum_sub_distrib,sum_add_distrib,sym] at t
  rw [←count w hu,←count w hv,←prod w hu hv,d,←load h o,←load h o,←inter h o] at t
  obtain ⟨a,c⟩:=atMark h w hu hi m
  have s:=w.arc.roomAt h hu i a c e (by rw [←prod w hu hv,d];decide)
  rw [←load h o,←load h o] at s
  simp only [spend,add_mul,sum_add_distrib] at s
  have cap (j:ℕ):
      (∑ z∈blueNeighbors A p,A (f j) z*A v z)+A (f (j+8)) v+A (f (j+1)) v ≤
        if A (f j) v=1 then 2 else deg A v-6:=by
    have q:=w.arc.sidesBound h v j
    change A (f (j+8)) v + A (f (j+1)) v + _ ≤ _ at q
    split
    next r => linarith only [q,h.red_cap _ _ r]
    next r =>
      have ne:f j≠v:=fun k => by
        have b:=(w.arc.run j).1.py.1
        rw [k,(mem_blueNeighbors.mp hv).2] at b
        contradiction
      have:=blueBound h ne ((h.binary _ _).resolve_right r)
      have:=(w.arc.run j).1.dy
      omega
  have q:=cap i
  have r:=cap (i+1)
  rw [show i+1+8=i+9 by rfl,w.arc.period,show i+1+1=i+2 by rfl] at r
  have:=val w hv hi
  have:=dig w hv (i+1)
  have:=dig w hv (i+2)
  have:=dig w hv (i+8)
  have:=(extra h w o hu).2
  have:=h.red_cap _ _ e
  have:=h.binary (f i) v
  have:=h.binary (f (i+1)) v
  split_ifs at q r <;> omega

end

variable {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f 9 x) (o:Order (blueNeighbors A p) l)

include h w o

theorem start : TrueRows A p 9 x l (base (l.map x)):=by
  intro g hg
  obtain ⟨i,hi,m⟩:=List.mem_flatMap.mp hg
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
  obtain ⟨m,hit⟩:=List.mem_filter.mp hy
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp m
  have e:=(o.mem u).mp hu
  have j:=List.mem_range.mp hi
  refine ⟨u,e,?_,rfl,List.mem_filter.mpr ⟨member h w o e j hit,?_⟩⟩
  · intro v hv eq
    obtain ⟨a,b⟩:=atMark h w e j hit
    obtain ⟨c,d⟩:=atMark h w hv j (by rwa [eq])
    obtain ⟨z,_,_,_,only⟩:=w.arc.tip h i
    exact (only v hv c d).trans (only u e a b).symm
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  have z:(actual A p 9 x l u).1=adj A l u:=rfl
  rw [z]
  refine ⟨?_,?_⟩
  · have:=(extra h w o e).2
    have:=(ranges h).high u
    omega
  rw [banned,mapped,adj,meet]
  apply empty
  intro v hv
  cases a:red A u v
  · rfl
  exact Bool.and_eq_false_iff.mpr (.inr (clear h w o e ((o.mem v).mp hv) (beq_iff_eq.mp a) j hit))

theorem loose (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (a:Unique (blueNeighbors A p) x u) (b:Unique (blueNeighbors A p) x v) (ne:x u≠x v) :
    valid (l.map x) (x u) (x v) (actual A p 9 x l u) (actual A p 9 x l v)=true:=by
  have c:=pair h w o hu hv a b ne
  have t:=w.arc.splitCommon h u v
  rw [←prod w hu hv,←inter h o] at t
  have p1:=(extra h w o hu).2
  have p2:=(extra h w o hv).2
  unfold valid
  unfold compatible at c
  simp only [show (actual A p 9 x l u).1=adj A l u from rfl,
    show (actual A p 9 x l v).1=adj A l v from rfl] at c ⊢
  rw [entry o u hv b,entry o v hu a,red,red,h.symm v u] at c ⊢
  rcases h.binary u v with e|e
  · have:=blueBound h (fun k => ne (congrArg x k)) e
    simp only [e,Int.reduceBEq,beq_self_eq_true,Bool.false_eq_true,ite_false,Bool.true_and,
      decide_eq_true_eq] at c ⊢
    omega
  exact (by simp only [e,beq_self_eq_true,ite_true,Bool.true_and] at c ⊢; exact c)

theorem shrink {d:List Group} (t:TrueRows A p 9 x l d):
    TrueRows A p 9 x l (reduce (l.map x) d):=by
  intro g m
  obtain ⟨⟨q,ys⟩,mem,rfl⟩:=List.mem_map.mp m
  obtain ⟨u,hu,eu,rfl,au⟩:=t _ mem
  refine ⟨u,hu,eu,rfl,List.mem_filter.mpr ⟨au,List.all_eq_true.mpr ?_⟩⟩
  rintro ⟨z,zs⟩ mz
  obtain ⟨v,hv,ev,rfl,av⟩:=t _ mz
  rw [Bool.or_eq_true,beq_iff_eq]
  by_cases e:x u=x v
  · exact .inl e
  exact .inr (List.any_eq_true.mpr ⟨_,av,loose h w o hu hv eu ev e⟩)

def realRow (A:M) (l s:List V) (u:V):Row:=(adj A l u,adj A s u)
def Good (A:M) (p:V) (x:V→ℕ) (l s:List V) (d:List Group):=
  ∀ g∈d, ∃ u∈blueNeighbors A p, Unique (blueNeighbors A p) x u ∧
    g.1=x u ∧ realRow A l s u∈g.2

variable {s:List V} (o3:SpareOrder A p f 9 s) {d:List Group}
include o3

omit o in
theorem painted (t:TrueRows A p 9 x l d) : Good A p x l s (paint d):=by
  intro g m
  obtain ⟨⟨q,ys⟩,mem,rfl⟩:=List.mem_map.mp m
  obtain ⟨u,hu,eu,rfl,au⟩:=t _ mem
  refine ⟨u,hu,eu,rfl,List.mem_flatMap.mpr ⟨_,au,List.mem_map.mpr ⟨adj A s u,?_,rfl⟩⟩⟩
  exact List.mem_filter.mpr ⟨tint o3.2 _,beq_iff_eq.mpr (parts h w o3 hu)⟩

omit w o o3 in
theorem page {q:V} (e:Full A u v) (high:22≤deg A u+deg A v)
    (du:A u q=1) (dv:A v q=1) (dq:deg A q=11):
    common A q u=2 ∨ common A q v=2:=by
  obtain ⟨z,n,a,b,_⟩:=nextPage h e du dv
  rcases h.binary q z with r|r
  · have:=budget h e du dv a b n r
    have:=sum_nonneg (s:=univ) fun i _ => Basic.Edge.miss_nn A u v q z i
    have:=deficit_nonnegative h q z
    have:=h.red_cap _ _ du
    have:=h.red_cap _ _ dv
    have:=h.red_cap _ _ a
    have:=h.red_cap _ _ b
    rw [comm h q,comm h q]
    omega
  have:=Basic.k4_deg h e.1 du a dv b r
  norm_num at this
  have:=(ranges h).low z
  omega

omit o3 in
theorem atRim (hu:u∈blueNeighbors A p) {i:ℕ} (hi:i<9):
    fullAt (l.map x) (x u) (adj A l u) i=true ↔ common A (f i) u=2:=by
  let a:=f (i+8)
  let c:=f (i+1)
  have st:=w.arc.run (i+8)
  rw [show i+8+1=i+9 by omega,w.arc.period,show i+8+2=i+1+9 by omega,w.arc.period] at st
  have ps:redCommon A p (f i)={a,c}:=by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨r,t⟩:=mem_redCommon.mp hz
      simpa only [mem_insert,mem_singleton] using onlyPages h st.1.pq st.1.py.1
        st.1.qy.1 st.2.2.1 st.2.2.2 st.2.1 r t
    rw [card_pair (show a≠c from st.2.1)]
    have:=card_redCommon h p (f i)
    have:=st.1.pq.2
    omega
  have eq:(∑ z∈redCommon A p (f i),A u z) +
      (∑ z∈blueNeighbors A p,A u z*A (f i) z)=common A (f i) u:=by
    rw [show redCommon A p (f i)=univ.filter (fun z => A p z=1 ∧ A (f i) z=1) by ext; simp,
      Basic.Edge.cross h,blueNeighbors,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases q:z=p
    · subst z; simp [rev h (mem_blueNeighbors.mp hu).2]
    rcases h.binary p z with y|y <;> rcases h.binary (f i) z with t|t <;> simp [y,t,Ne.symm q]
  rw [ps,sum_pair (show a≠c from st.2.1),h.symm u a,h.symm u c] at eq
  rw [fullAt,beq_iff_eq,←Int.ofNat_inj,Nat.cast_add,Nat.cast_add,dig w hu,dig w hu,
    column w o hi,inter h o,←eq]
  rfl

omit o o3 in
theorem one (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) {z:V}
    (hz:z∈blueNeighbors A p) (e:A u v=1) (a:A u z=1) (b:A v z=1) : dot 9 (x u) (x z)<2:=by
  have t:=w.arc.splitCommon h u z
  rw [←prod w hu hz] at t
  have c:=single_le_sum (s:=blueNeighbors A p) (f:=fun i => A u i*A z i)
    (fun i _ => by rw [←rd h,←rd h]; positivity) hv
  rw [e,rev h b] at c
  have := ((add_le_add_right c _).trans t).trans (h.red_cap _ _ a)
  omega

theorem actualScore (hu:u∈blueNeighbors A p):
    (score (x u) (realRow A l s u):ℤ)=deg A u:=by
  rw [score,realRow,parts (l:=l) h w o3 hu,Nat.cast_add,Nat.cast_add]
  exact (extra h w o hu).2

theorem goodPages (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (e:A u v=1) {c:ℕ} (hc:(c:ℤ)=common A u v):
    pages (l.map x) (x u) (x v) (realRow A l s u) (realRow A l s v) c=true:=by
  rw [pages,Bool.and_eq_true]
  constructor
  · simp only [realRow,adj,heavy,mapped,meet,join,beq_iff_eq]
    apply empty
    intro z hz
    have hz:=(o.mem z).mp hz
    rcases h.binary u z with a|a
    · simp [red,a]
    rcases h.binary v z with b|b
    · simp [red,b]
    simp [one h w hu hv hz e a b,one h w hv hu hz (rev h e) b a]
  apply List.all_eq_true.mpr
  intro i hi
  have hi:=List.mem_range.mp hi
  rw [Bool.or_eq_true]
  by_cases m:(x u).testBit i && (x v).testBit i
  case neg => exact .inl (by simp [Bool.eq_false_iff.mpr m])
  right
  rw [Bool.and_eq_true] at m
  obtain ⟨a,bv⟩:=m
  have au:A (f i) u=1:=by rw [←val w hu hi,b,a]; rfl
  have av:A (f i) v=1:=by rw [←val w hv hi,b,bv]; rfl
  have q:=(w.arc.run i).1.dy
  have left (d:deg A u=12) (f1:common A (f i) u=2):deg A v=11 ∧ common A (f i) v=2:=by
    obtain ⟨r,t⟩:=rimPage h d (memRim.mpr ⟨flip h ⟨au,f1⟩,q⟩) e av
    exact ⟨(memRim.mp r).2,t.2⟩
  have right (d:deg A v=12) (f1:common A (f i) v=2):deg A u=11 ∧ common A (f i) u=2:=by
    obtain ⟨r,t⟩:=rimPage h d (memRim.mpr ⟨flip h ⟨av,f1⟩,q⟩) (rev h e) au
    exact ⟨(memRim.mp r).2,t.2⟩
  have last (d:22≤deg A u+deg A v) (r:common A u v=2):=page h ⟨e,r⟩ d (rev h au) (rev h av) q
  have du:=actualScore h w o o3 hu
  have dv:=actualScore h w o o3 hv
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,
    bne_iff_ne,ne_eq,decide_eq_true_eq,show (realRow A l s u).1=adj A l u from rfl,
    show (realRow A l s v).1=adj A l v from rfl,atRim h w o hu hi,atRim h w o hv hi]
  omega

theorem linked (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (a:Unique (blueNeighbors A p) x u) (b:Unique (blueNeighbors A p) x v) (ne:x u≠x v) :
    agree (l.map x) (x u) (x v) (realRow A l s u) (realRow A l s v)=true:=by
  have t:=both h w o o3 hu hv
  have p1:=actualScore h w o o3 hu
  have p2:=actualScore h w o o3 hv
  simp only [agree,show (realRow A l s u).1=adj A l u from rfl,
    show (realRow A l s v).1=adj A l v from rfl,
    entry o u hv b,entry o v hu a,red,h.symm v u]
  rcases h.binary u v with e|e
  · have:=blueBound h (fun k => ne (congrArg x k)) e
    simp only [e,Int.reduceBEq,beq_self_eq_true,Bool.false_eq_true,ite_false,Bool.true_and,
      decide_eq_true_eq,show (realRow A l s u).2=adj A s u from rfl,
      show (realRow A l s v).2=adj A s v from rfl]
    omega
  have:=h.red_cap _ _ e
  simp only [e,beq_self_eq_true,ite_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · simp only [realRow]; omega
  apply goodPages h w o o3 hu hv e
  simpa only [realRow,Nat.cast_add] using t
