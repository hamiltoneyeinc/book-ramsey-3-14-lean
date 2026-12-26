module
public import LeapsInBounds.Proofs.B314.WheelUnion
public import LeapsInBounds.Proofs.B314.Spare

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star
open Finset Base
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def wt (x:ℕ) := x%63
def cut (x y:ℕ) := x-(x &&& y)

def b (t i:Nat) := (t.testBit i).toNat
def digit (n t i:Nat) := b t (i%n)
def dot (n t u:Nat) := ((List.range n).map fun i => b t i*b u i).sum
def mass (n t:Nat) := ((List.range n).map (b t)).sum
def mark (n t i:Nat) := b t i + digit n t (i+1) == 2

def mask {α:Type} (f:α→Bool) : List α→Nat
  | [] => 0
  | x::xs => 64*mask f xs + (f x).toNat

def col (r:List Nat) (i:Nat) := mask (fun y => y.testBit i) r

def ones (q:Nat) := 0 :: ((List.range 19).map (fun i => 64^i)).filter fun z => z &&& q != 0

/-- An exterior neighbour set and the number of hits off the cycle among
the pivot's neighbours. -/
abbrev Row := Nat × Nat
abbrev Group := Nat × List Row

def slots (a c g bad:Nat) :=
  (ones g).flatMap fun d =>
    let z:=cut g d
    if z &&& bad != 0 then [] else
    (ones (cut a bad)).flatMap fun x => (ones (cut c bad)).map fun y => z ||| x ||| y

def rows (n:Nat) (r:List Nat) (i t:Nat) : List Row :=
  let a:=col r i
  let c:=col r ((i+1)%n)
  let g:=mask (fun y => b y i + digit n y (i+1) == 0) r
  let bad:=mask (fun y => decide (2 < dot n t y)) r
  let cost (j:Nat):=digit n t (j+(n-1))+digit n t (j+1)
  (slots a c g bad).flatMap fun x =>
    let m:=wt x
    let pay (j:Nat):=cost j + wt (x &&& col r j)
    if 5 ≤ m && ((List.range n).all fun j => !t.testBit j || pay j ≤ 2) then
      ((List.range (13-n)).filter fun e =>
        (List.range n).all fun j => t.testBit j || pay j+6 ≤ mass n t + m + e).map (x,·)
    else []

def compatible (n:Nat) (r:List Nat) (t u:Nat) (x y:Row) :=
  let a:=x.1 &&& mask (· == u) r != 0
  let c:=y.1 &&& mask (· == t) r != 0
  let both:=dot n t u + wt (x.1 &&& y.1)
  a == c && if a then both + (x.2+y.2-(12-n)) ≤ 2 else
    17+both ≤ mass n t + wt x.1 + mass n u + wt y.1 + (12-n)

def groups (n:Nat) (r:List Nat) (js:List Nat) : List Group :=
  js.flatMap fun i => ((r.filter fun t => mark n t i).map fun t => (t,rows n r i t))

def refineRows (n:Nat) (r:List Nat) (d:List Group) : List Group :=
  d.map fun (t,xs) => (t,xs.filter fun x => d.all fun (u,ys) =>
    t == u || ys.any (compatible n r t u x))

def iter (n:Nat) (r:List Nat) : Nat → List Group → Bool
  | 0,d => d.any fun g => g.2.isEmpty
  | k+1,d => (d.any fun g => g.2.isEmpty) || iter n r k (refineRows n r d)

def reject (n:Nat) (r js:List Nat) (k:Nat) := iter n r k (groups n r js)

section

variable {l:List V} {s:Finset V} {u v:V→Bool}

theorem bitMask (l:List V) (u:V→Bool) (j:ℕ) :
    (mask u l).testBit j = (decide (j%6=0) && (l[j/6]?.map u).getD false):=by
  induction l generalizing j with
  | nil => simp [mask]
  | cons a l ih =>
    rw [mask,Nat.testBit_two_pow_mul_add _ (i:=6) (by cases u a <;> decide)]
    by_cases h:j<6
    · simp [h,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Bool.toNat]
      cases u a <;> interval_cases j <;> decide
    rw [ite_eq_right h,ih,show j/6=(j-6)/6+1 by omega,show (j-6)%6=j%6 by omega]
    simp

theorem meet (u v:V→Bool) (l:List V) :
    mask u l &&& mask v l=mask (fun z => u z && v z) l:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,bitMask]
  cases l[j/6]? <;> simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem join (u v:V→Bool) (l:List V) :
    mask u l ||| mask v l=mask (fun z => u z || v z) l:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or,bitMask]
  cases l[j/6]? <;> simp [Bool.and_or_distrib_left]

theorem minus (u v:V→Bool) (l:List V) :
    cut (mask u l) (mask v l)=mask (fun z => u z && !v z) l:=by
  rw [cut,meet]
  apply Nat.sub_eq_of_eq_add
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mask,ih]
    cases u a <;> cases v a <;> simp <;> omega

theorem identical (e:∀ z∈l,u z=v z):mask u l=mask v l:=by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mask,mask,e a List.mem_cons_self,ih (fun z hz => e z (by simp [hz]))]

theorem empty (e:∀ z∈l,u z=false):mask u l=0:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mask,e a List.mem_cons_self,ih (fun z hz => e z (by simp [hz]))]
    rfl

theorem small (len:l.length≤19) (u:V→Bool) :
    wt (mask u l)=(l.map fun z => (u z).toNat).sum ∧ wt (mask u l)≤l.length:=by
  induction l with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons a l ih =>
    simp only [List.length_cons] at len ⊢
    obtain ⟨eq,h⟩:=ih (by omega)
    simp only [mask,List.map_cons,List.sum_cons,←eq,wt] at *
    cases u a <;> simp <;> omega

structure Order (s:Finset V) (l:List V) : Prop where
  same : (l:Multiset V)=s.val
  len : l.length=19

theorem Order.mem (o:Order s l) (z:V):z∈l ↔ z∈s:=by
  change z∈(l:Multiset V) ↔ z∈s.val
  rw [o.same]

theorem Order.size (o:Order s l) (u:V→Bool) :
    (wt (mask u l):ℤ)=∑ z∈s,((u z).toNat:ℤ):=by
  rw [(small o.len.le u).1,Nat.cast_list_sum,←Multiset.sum_coe,←Multiset.map_coe,←Multiset.map_coe,
    o.same,Multiset.map_map]
  rfl

theorem single (len:l.length≤19) (one:wt (mask u l)≤1)
    (sub:∀ z∈l,u z=true→v z=true):mask u l∈ones (mask v l):=by
  have special (w:List V) (sub:∀ z∈w,u z=true→v z=true) (k:wt (mask u w)≤1) (sz:w.length≤19):
      mask u w=0∨∃ i<w.length,mask u w=64^i ∧ 64^i &&& mask v w≠0:=by
    suffices mask u w=0∨∃ i<w.length,mask u w=64^i by
      rcases this with h|⟨i,hi,e⟩
      · exact .inl h
      refine .inr ⟨i,hi,e,?_⟩
      rw [←e,meet,identical (v:=u) (fun z hz => by
        cases b:u z with
        | false => simp
        | true => simp [sub z hz b]),e]
      exact pow_ne_zero _ (by decide)
    clear sub
    induction w with
    | nil => exact .inl rfl
    | cons a w ih =>
      have t:=(small sz u).1
      rw [List.map_cons,List.sum_cons,←(small (l:=w) (by simp at sz; omega) u).1] at t
      simp only [List.length_cons] at sz ⊢
      cases b:u a <;> rw [b] at t <;> simp only [mask,b,Bool.toNat_true,Bool.toNat_false] at *
      · rcases ih (by omega) (by omega) with e|⟨i,hi,e⟩
        · exact .inl (by simp [e])
        exact .inr ⟨i+1,by omega,by simp [e,pow_succ,Nat.mul_comm]⟩
      rcases ih (by omega) (by omega) with e|⟨i,hi,e⟩
      · exact .inr ⟨0,by omega,by simp [e]⟩
      have lo:0<wt (mask u w):=by
        rw [e,wt,Nat.pow_mod]
        simp
      omega
  rcases special l sub one len with e|⟨i,hi,e,h⟩
  · exact List.mem_cons.mpr (.inl e)
  rw [e]
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨i,List.mem_range.mpr (by omega),rfl⟩,bne_iff_ne.mpr h⟩)

end

section

def red (A:M) (u z:V) := A u z == 1
def adj (A:M) (l:List V) (u:V) := mask (red A u) l
def actual (A:M) (p:V) (n:ℕ) (x:V→ℕ) (l:List V) (u:V) : Row :=
  (adj A l u,(common A p u - mass n (x u)).toNat)

variable {A:M} {p u v:V} {n:ℕ} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f n x) (o:Order (blueNeighbors A p) l)

theorem mapped {g:ℕ→Bool} : mask g (l.map x)=mask (g ∘ x) l:=by
  induction l <;> simp [mask, *]

include w
theorem val (hu:u∈blueNeighbors A p) {i:ℕ} (hi:i<n) :
    (b (x u) i:ℤ)=A (f i) u:=(w.realizes _ hu).2 i hi

theorem dig (hu:u∈blueNeighbors A p) (i:ℕ) :
    (digit n (x u) i:ℤ)=A (f i) u:=
  (val w hu (Nat.mod_lt i (by have:=w.len; omega))).trans (by rw [w.arc.modEq])

include h in
theorem atMark (hu:u∈blueNeighbors A p) {i:ℕ} (hi:i<n) (m:mark n (x u) i) :
    A (f i) u=1 ∧ A (f (i+1)) u=1:=by
  rw [mark,beq_iff_eq] at m
  have:=val w hu hi
  have:=dig w hu (i+1)
  have:=h.binary (f i) u
  have:=h.binary (f (i+1)) u
  constructor <;> omega

theorem prod (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) :
    (dot n (x u) (x v):ℤ)=∑ i∈range n,A (f i) u*A (f i) v:=by
  rw [dot,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
  exact sum_congr rfl fun i hi => by rw [Nat.cast_mul,val w hu (mem_range.mp hi),val w hv (mem_range.mp hi)]

theorem count (hu:u∈blueNeighbors A p) :
    (mass n (x u):ℤ)=∑ i∈range n,A (f i) u:=by
  rw [mass,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
  exact sum_congr rfl fun i hi => val w hu (mem_range.mp hi)

include h
omit w in
theorem rd (u z:V):((red A u z).toNat:ℤ)=A u z:=by
  rcases h.binary u z with e|e <;> simp [red,e]

theorem redDot (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) (r:A u v=1):
    dot n (x u) (x v)≤2:=by
  have nn:0≤∑ z∈blueNeighbors A p,A u z*A v z:=by
    apply sum_nonneg
    intro z _
    rw [←rd h,←rd h]
    positivity
  have:=w.arc.splitCommon h u v
  have:=prod w hu hv
  have:=h.red_cap _ _ r
  omega

include o
omit w in
theorem load (u:V) : (wt (adj A l u):ℤ)=∑ z∈blueNeighbors A p,A u z:=by
  simp only [adj,o.size,rd h]

omit w in
theorem inter (u v:V) :
    (wt (adj A l u &&& adj A l v):ℤ)=∑ z∈blueNeighbors A p,A u z*A v z:=by
  rw [adj,adj,meet,o.size]
  apply sum_congr rfl
  intro z _
  rw [←rd h u,←rd h v]
  cases red A u z <;> cases red A v z <;> decide

omit h in
theorem column {i:ℕ} (hi:i<n):col (l.map x) i=adj A l (f i):=by
  rw [col,mapped]
  apply identical
  intro z hz
  have a:=val w ((o.mem z).mp hz) hi
  simp only [Function.comp_apply,red,←a,b]
  cases (x z).testBit i <;> decide

omit o h in
theorem frame :
    (range n).image f⊆redNeighbors A p ∧ Set.InjOn f ↑(range n):=by
  refine ⟨?_,fun _ a _ b => w.arc.distinct (mem_range.mp a) (mem_range.mp b)⟩
  intro z hz
  obtain ⟨i,_,rfl⟩:=mem_image.mp hz
  exact mem_redNeighbors.mpr (w.arc.run i).1.py.1

omit o in
theorem spareMass (hu:u∈blueNeighbors A p) :
    (∑ z∈Profile.outside A p f n,A z u)+(mass n (x u):ℤ)=common A p u := by
  rw [count w hu,←sum_image (f:=fun z => A z u) (frame w).2,Profile.outside,sum_sdiff (frame w).1]
  unfold common redNeighbors
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases h.binary p i with e|e <;> simp [e]

theorem extra (hu:u∈blueNeighbors A p) :
    (actual A p n x l u).2 < 13-n ∧
    (mass n (x u):ℤ)+wt (adj A l u)+(actual A p n x l u).2=deg A u:=by
  let R:=(range n).image f
  let S:=redNeighbors A p
  have e:common A p u = (∑ z∈S \ R,A z u) + (mass n (x u):ℤ):=(spareMass h w hu).symm
  have low:0≤∑ z∈S \ R,A z u:=sum_nonneg fun z _ => by have:=h.binary z u; omega
  have up:=sum_le_sum (s:=S \ R) (f:=fun z => A z u) (g:=fun _ => (1:ℤ))
    fun z _ => by have:=h.binary z u; omega
  rw [sum_const,nsmul_eq_mul,mul_one,show (S \ R).card=12-n from w.outsideSize h] at up
  unfold R S at up e low
  have:=w.arc.len
  have:=(w.arc.load h hu).1
  have e2:(actual A p n x l u).2=(∑ z∈redNeighbors A p \ (range n).image f,A z u).toNat:=by
    unfold actual
    rw [e,add_sub_cancel_right]
  rw [e2,load h o,←Int.ofNat_lt,Int.toNat_of_nonneg low]
  refine ⟨up.trans_lt (by omega),?_⟩
  rw [this,e]
  ring

theorem near (hu:u∈blueNeighbors A p) (i:ℕ) (hi:i<n) :
    let q:=digit n (x u) (i+(n-1))+digit n (x u) (i+1)+wt (adj A l u &&& col (l.map x) i)
    (A (f i) u=1→q≤2) ∧ (A (f i) u=0→q+6≤mass n (x u)+wt (adj A l u)+(actual A p n x l u).2):=by
  have cap:=w.arc.sidesBound h u i
  rw [←dig w hu,←dig w hu,←inter h o,←column w o hi,Nat.and_comm] at cap
  have ne:f i≠u:=by
    intro e
    have t:=(w.arc.run i).1.py.1
    rw [e,(mem_blueNeighbors.mp hu).2] at t
    contradiction
  dsimp only
  constructor
  · intro a; have:=h.red_cap _ _ a; omega
  intro e
  have:=blueBound h ne e
  have:=(w.arc.run i).1.dy
  have:=(extra h w o hu).2
  omega

end

section

variable {A:M} {p u v:V} {n:ℕ} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f n x) (o:Order (blueNeighbors A p) l)

include h w o
theorem member (hu:u∈blueNeighbors A p) {i:ℕ} (hi:i<n) (m:mark n (x u) i) :
    actual A p n x l u∈rows n (l.map x) i (x u):=by
  obtain ⟨a,c⟩:=atMark h w hu hi m
  let U:=red A u
  let L:=red A (f i)
  let R:=red A (f (i+1))
  let G (z:V):= !L z && !R z
  let D (z:V):=decide (2 < dot n (x u) (x z))
  have gap:mask (fun y => b y i+digit n y (i+1)==0) (l.map x)=mask G l:=by
    rw [mapped]
    apply identical
    intro z hz
    have e:=(o.mem z).mp hz
    have e1:=val w e hi
    have e2:=dig w e (i+1)
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,G,L,R,red,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true',beq_eq_false_iff_ne]
    have:=h.binary (f i) z
    have:=h.binary (f (i+1)) z
    omega
  have ok (z:V) (hz:z∈l) (r:U z=true):D z=false:=
    decide_eq_false (not_lt.mpr (redDot h w hu ((o.mem z).mp hz) (beq_iff_eq.mp r)))
  have one (j k:ℕ) (e:A (f j) u=1) (g:A (f k) u=1) (jk:A (f j) (f k)=1):
      mask (fun z => red A (f j) z && U z) l∈ones (cut (adj A l (f j)) (mask D l)):=by
    rw [adj,minus]
    apply single o.len.le
    · have low:=single_le_sum (f:=fun a => A (f a) (f j)*A (f a) u)
        (fun a _ => by rw [←rd h,←rd h]; positivity)
        (mem_range.mpr (Nat.mod_lt k (show 0<n by omega)))
      rw [w.arc.modEq,rev h jk,g,one_mul] at low
      rw [←meet,←Int.ofNat_le]
      change (wt (adj A l (f j) &&& adj A l u):ℤ) ≤ 1
      rw [inter h o (f j) u]
      linarith! only [low,w.arc.splitCommon h (f j) u,h.red_cap _ _ e]
    intro z hz t
    rw [Bool.and_eq_true] at t
    obtain ⟨l,r⟩:=t
    simp [l,ok z hz r]
  let H (z:V):=G z && !U z
  have missing:mask H l∈ones (mask G l):=by
    apply single o.len.le _ (fun _ _ t => by unfold H at t; rw [Bool.and_eq_true] at t; exact t.1)
    have line (z:V) (_:z∈blueNeighbors A p):
        ((H z).toNat:ℤ)+A u z+A (f i) z+A (f (i+1)) z≤
          1+Arc.spend A f u i z+A (f i) z*A (f (i+1)) z:=by
      unfold H G L R U red Arc.spend
      rcases h.binary u z with e|e <;> rcases h.binary (f i) z with q|q <;>
        rcases h.binary (f (i+1)) z with b|b <;> rw [e,q,b] <;> decide
    have s:=sum_le_sum line
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,w.rows] at s
    rw [←Int.ofNat_le,o.size]
    rw [w.arc.overlap h i,w.arc.col h i,w.arc.col h (i+1)] at s
    have q:=s.trans (add_le_add_left (add_le_add_right (w.arc.upper h i a c) 19) 1)
    have r:=(add_le_add_left (add_le_add_left (add_le_add_right
      (w.arc.load h hu).2 (∑ z∈blueNeighbors A p,((H z).toNat:ℤ))) 8) 8).trans q
    exact (show ∀ z:ℤ,z+5+8+8≤19+2+1→z≤1 by omega) _ r
  have av:adj A l u∈slots (adj A l (f i)) (adj A l (f (i+1))) (mask G l) (mask D l):=by
    rw [slots,List.mem_flatMap]
    refine ⟨_,missing,?_⟩
    rw [minus]
    have z:mask (fun z => G z && !H z) l &&& mask D l=0:=by
      rw [meet]
      apply empty
      intro z hz
      cases r:U z
      · simp [H,r]
      simp [ok z hz r]
    dsimp only
    rw [z,ite_eq_right (by decide),List.mem_flatMap]
    refine ⟨_,one i (i+1) a c (rev h (w.arc.run i).1.qy.1),
      List.mem_map.mpr ⟨_,one (i+1) i c a (w.arc.run i).1.qy.1,?_⟩⟩
    rw [join,join]
    apply identical
    intro z _
    change ((G z && !H z || L z && U z || R z && U z) = U z)
    unfold H G
    cases L z <;> cases R z <;> cases U z <;> decide
  rw [rows]
  dsimp only
  rw [column w o hi,column w o (Nat.mod_lt _ (by omega)),w.arc.modEq,gap,mapped,List.mem_flatMap]
  refine ⟨_,av,?_⟩
  have lo:5≤wt (adj A l u):=by
    rw [←Int.ofNat_le,load h o]
    exact (w.arc.load h hu).2
  split
  · refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (extra h w o hu).1,
      List.all_eq_true.mpr ?_⟩,rfl⟩
    intro j hj
    have hj:=List.mem_range.mp hj
    rw [Bool.or_eq_true]
    cases z:(x u).testBit j
    · exact .inr (decide_eq_true ((near h w o hu j hj).2 (by rw [←val w hu hj,b,z]; rfl)))
    exact .inl rfl
  next no =>
    apply False.elim
    apply no
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true lo,List.all_eq_true.mpr ?_⟩
    intro j hj
    have hj:=List.mem_range.mp hj
    rw [Bool.or_eq_true]
    cases z:(x u).testBit j
    · exact .inl rfl
    exact .inr (decide_eq_true ((near h w o hu j hj).1 (by rw [←val w hu hj,b,z]; rfl)))

end

section

def Unique (B:Finset V) (x:V→ℕ) (u:V):=∀ v∈B,x v=x u→v=u

def TrueRows (A:M) (p:V) (n:ℕ) (x:V→ℕ) (l:List V) (d:List Group):=
  ∀ g∈d, ∃ u∈blueNeighbors A p, Unique (blueNeighbors A p) x u ∧
    g.1=x u ∧ actual A p n x l u∈g.2

variable {A:M} {p u v:V} {n:ℕ} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f n x) (o:Order (blueNeighbors A p) l)

include h w o
omit w h in
theorem entry (u:V) (hv:v∈blueNeighbors A p) (e:Unique (blueNeighbors A p) x v):
    (adj A l u &&& mask (· == x v) (l.map x) != 0)=red A u v:=by
  rw [adj,mapped,meet]
  cases a:red A u v with
  | false =>
    rw [empty]
    · rfl
    intro z hz
    by_cases q:x z=x v
    · simp [e z ((o.mem _).mp hz) q,a]
    simp [q]
  | true =>
    apply bne_iff_ne.mpr
    intro eq
    have q:=congrArg (fun y:ℕ => (wt y:ℤ)) eq
    rw [o.size] at q
    rw [sum_eq_single_of_mem v hv] at q
    · simp [a,wt] at q
    intro z hz ne
    have g:x z≠x v:=fun r => ne (e z hz r)
    simp [g]

theorem pair (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (a:Unique (blueNeighbors A p) x u) (b:Unique (blueNeighbors A p) x v) (ne:x u≠x v) :
    compatible n (l.map x) (x u) (x v) (actual A p n x l u) (actual A p n x l v)=true:=by
  have t:=w.arc.unionBound h hu hv
  have sym (y:V) (j:ℕ):A y (f j)=A (f j) y:=h.symm _ _
  simp only [Arc.reach,sum_sub_distrib,sum_add_distrib,sym] at t
  rw [←count w hu,←count w hv,←prod w hu hv,←load h o,←load h o,←inter h o] at t
  have s:=w.arc.splitCommon h u v
  rw [←prod w hu hv,←inter h o] at s
  have e:=(extra h w o hu).2
  have f':=(extra h w o hv).2
  have:=w.arc.len
  unfold compatible
  simp only [show (actual A p n x l u).1=adj A l u from rfl,
    show (actual A p n x l v).1=adj A l v from rfl]
  rw [entry o u hv b,entry o v hu a,red,red,h.symm v u]
  rcases h.binary u v with r|r
  · have:=blueBound h (fun k => ne (congrArg x k)) r
    simp only [r,Int.reduceBEq,beq_self_eq_true,Bool.false_eq_true,ite_false,Bool.true_and,decide_eq_true_eq]
    omega
  have:=h.red_cap _ _ r
  simp only [r,beq_self_eq_true,ite_true,Bool.true_and,decide_eq_true_eq]
  omega

theorem keep {d:List Group} (t:TrueRows A p n x l d):
    TrueRows A p n x l (refineRows n (l.map x) d):=by
  intro g m
  obtain ⟨⟨q,ys⟩,mem,rfl⟩:=List.mem_map.mp m
  obtain ⟨u,hu,eu,rfl,au⟩:=t _ mem
  refine ⟨u,hu,eu,rfl,List.mem_filter.mpr ⟨au,List.all_eq_true.mpr ?_⟩⟩
  rintro ⟨z,zs⟩ mz
  obtain ⟨v,hv,ev,rfl,av⟩:=t _ mz
  rw [Bool.or_eq_true,beq_iff_eq]
  by_cases e:x u=x v
  · exact .inl e
  exact .inr (List.any_eq_true.mpr ⟨_,av,pair h w o hu hv eu ev e⟩)

theorem sound (js:List ℕ) (k:ℕ) (lt:∀ j∈js,j<n) : reject n (l.map x) js k=false:=by
  have t:TrueRows A p n x l (groups n (l.map x) js):=by
    intro g hg
    obtain ⟨i,hi,m⟩:=List.mem_flatMap.mp hg
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    obtain ⟨m,hit⟩:=List.mem_filter.mp hy
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp m
    have e:=(o.mem u).mp hu
    refine ⟨u,e,?_,rfl,member h w o e (lt _ hi) hit⟩
    intro v hv eq
    obtain ⟨a,b⟩:=atMark h w e (lt _ hi) hit
    obtain ⟨c,d⟩:=atMark h w hv (lt _ hi) (by rwa [eq])
    obtain ⟨z,_,_,_,only⟩:=w.arc.tip h i
    exact (only v hv c d).trans (only u e a b).symm
  unfold reject
  generalize groups n (l.map x) js=d at *
  have ok (d) (t:TrueRows A p n x l d):(d.any fun g => g.2.isEmpty)=false:=by
      apply List.any_eq_false.mpr
      intro g hg
      obtain ⟨_,_,_,_,a⟩:=t g hg
      simpa using List.ne_nil_of_mem a
  induction k generalizing d with
  | zero => exact ok d t
  | succ k ih => rw [iter,ok d t]; exact ih _ (keep h w o t)

end
