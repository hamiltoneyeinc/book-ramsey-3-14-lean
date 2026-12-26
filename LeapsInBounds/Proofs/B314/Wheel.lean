module

public import LeapsInBounds.Proofs.B314.Triangle

@[expose] public section

namespace LeapsInBounds.Proofs.B314.Triangle
open Finset Base
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Basic.Edge (cross)
section
variable {A:M} {p q y:V} {n:ℕ} {f:ℕ→V} (h:Avoid A)

def Run (A:M) (p:V) (f:ℕ→V):=
  ∀ i, Spoke A p (f (i+1)) (f i)∧Other A p (f (i+1)) (f i) (f (i+2))

structure Arc (A:M) (p:V) (f:ℕ→V) (n:ℕ):Prop where
  run:Run A p f
  distinct:∀ {i j}, i < n→ j < n→ f i=f j→ i=j
  period:∀ i, f (i+n)=f i
  len:3≤n∧n≤12

include h
theorem march (s:Spoke A p q y):∃ f, Run A p f:= by
  let T:={v:V×V // Spoke A p v.2 v.1}
  have next (v:T):∃ u:T, u.1.1=v.1.2∧Other A p v.1.2 v.1.1 u.1.2:= by
    obtain ⟨x,ne,px,qx,_⟩:=nextPage h v.2.pq v.2.py.1 v.2.qy.1
    have e:Other A p v.1.2 v.1.1 x:=⟨ne,px,qx⟩
    exact ⟨⟨(_,x),(step h v.2 e).1⟩,rfl,e⟩
  let t (i:ℕ):=Nat.rec (motive:= fun _ => T) ⟨(y,q),s⟩ (fun _ v => (next v).choose) i
  have shift (i:ℕ):(t (i+1)).1.1=(t i).1.2:=(next (t i)).choose_spec.1
  refine ⟨fun i => (t i).1.1,fun i => ?_⟩
  dsimp only
  rw [show i+2=i+1+1 by rfl,shift (i+1),shift i]
  exact ⟨(t i).2,(next (t i)).choose_spec.2⟩

theorem cycle (s:Spoke A p q y):∃ f n, Arc A p f n:= by
  classical
  obtain ⟨r,t⟩:=march h s
  have gap:∃ n:ℕ, 0 < n∧∃ i, r (i+n)=r i:= by
    by_contra no
    have inj:Function.Injective r:= by
      intro i j eq
      rcases lt_trichotomy i j with l|e|l
      · exact (no ⟨j-i,by omega,i,by rw [Nat.add_sub_of_le l.le,eq]⟩).elim
      · exact e
      exact (no ⟨i-j,by omega,j,by rw [Nat.add_sub_of_le l.le,eq]⟩).elim
    exact (Set.infinite_range_of_injective inj) (Set.toFinite _)
  let n:=Nat.find gap
  obtain ⟨pos,i,close⟩:=Nat.find_spec gap
  let f (k:ℕ):=r (i+k)
  have run:Run A p f:= fun k => by simpa [f,Nat.add_assoc] using t (i+k)
  have back:f n=f 0:= by simpa [f,n] using close
  have ds {j k:ℕ} (hj:j < n) (hk:k < n) (e:f j=f k):j=k:= by
    have up {u v:ℕ} (le:u < v) (eq:f v=f u):n≤v-u:=
      Nat.find_min' gap ⟨by omega,i+u,by rw [Nat.add_assoc,Nat.add_sub_of_le le.le]; exact eq⟩
    rcases lt_trichotomy j k with l|l|l
    · have:=up l e.symm; omega
    · exact l
    have:=up l e; omega
  have long:3≤n:= by
    change 0 < n at pos
    have one:=red_ne h (run 0).1.qy.1
    have two:=(run 0).2.1
    by_contra! a
    rcases show n=1∨n=2 by omega with e|e <;> rw [e] at back
    · exact one back
    exact two back.symm
  have front:f (n+1)=f 1:= by
    obtain ⟨v,u⟩:=run (n-1)
    rw [show n-1+1=n by omega,back] at v u
    rw [show n-1+2=n+1 by omega] at u
    have ne:f (n-1)≠f 1:= fun e => by have:=ds (by omega) (by omega) e; omega
    have w:=(run 0).1
    exact (onlyPages h v.pq v.py.1 v.qy.1 w.pq.1 (rev h w.qy.1) ne u.2.1 u.2.2).resolve_left u.1.symm
  have per (j:ℕ):f (j+n)=f j∧f (j+n+1)=f (j+1):= by
    induction j with
    | zero => simpa using And.intro back front
    | succ j ih =>
      rw [show j.succ+n=j+n+1 by omega]
      refine ⟨ih.2,?_⟩
      obtain ⟨a,u⟩:=run j
      have v:=(run (j+n)).2
      rw [ih.1,ih.2] at v
      exact (onlyPages h a.pq a.py.1 a.qy.1 u.2.1 u.2.2 u.1 v.2.1 v.2.2).resolve_left v.1.symm
  have sub:(range n).image f⊆redNeighbors A p:= by
    intro x hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    exact mem_redNeighbors.mpr (run j).1.py.1
  have card:=card_le_card sub
  rw [card_image_of_injOn (fun _ a _ b => ds (mem_range.mp a) (mem_range.mp b)),card_range] at card
  have:=card_redNeighbors h p
  have:=s.dp
  exact ⟨f,n,run,@ds,fun j => (per j).1,long,by omega⟩

namespace Arc
variable (w:Arc A p f n)
include w

theorem col (i:ℕ):∑ v∈blueNeighbors A p, A (f i) v=8:= by
  have t:=cnt_blue h {f i} p
  have s:=(w.run i).1
  simp only [cnt,sum_singleton,s.dy,s.py.2,s.py.1] at t
  exact t

theorem three (i:ℕ) {v:V} (hv:v∈blueNeighbors A p):
    1≤A (f i) v + A (f (i+1)) v + A (f (i+2)) v:= by
  have:=h.binary (f i) v
  have:=h.binary (f (i+1)) v
  have:=h.binary (f (i+2)) v
  have:=(step h (w.run i).1 (w.run i).2).2.2.2.2 v (mem_blueNeighbors.mp hv).2
  omega

theorem four (i:ℕ) {v:V} (hv:v∈blueNeighbors A p):
    A (f i) v + A (f (i+1)) v + A (f (i+2)) v + A (f (i+3)) v≤2:= by
  let a:=f i
  let b:=f (i+1)
  let c:=f (i+2)
  let d:=f (i+3)
  have s:Spoke A p b a:=(w.run i).1
  have t:Spoke A p c b:=(w.run (i+1)).1
  have r:Spoke A p d c:=(w.run (i+2)).1
  have ub (x:V) (ne:a≠x) (dx:deg A x=11):common A a x≤5:= by
    rcases h.binary a x with e|e
    · have:=blueBound h ne e
      rw [s.dy,dx] at this
      omega
    exact (h.red_cap _ _ e).trans (by decide)
  have ac:A a c=0:=(step h s (w.run i).2).2.1
  have ad:a≠d:= fun e => by have k:=r.qy.1; rw [←e,ac] at k; contradiction
  let B:=blueNeighbors A p
  let cost (z:V):=A a z * (A b z + A c z + A d z)
  have total:∑ z∈B, cost z≤8:= by
    have q:=sum_le_sum_of_subset_of_nonneg (f:=cost)
      (subset_univ (insert p (insert b B))) (fun z _ _ => by
        unfold cost
        apply mul_nonneg
        · have:=h.binary a z; omega
        have:=h.binary b z
        have:=h.binary c z
        have:=h.binary d z
        omega)
    have pb:=red_ne h s.pq.1
    rw [sum_insert (by simp [pb,B]),sum_insert (by simp [B,s.pq.1])] at q
    have op:cost p=3:= by
      simp [cost,rev h s.py.1,rev h s.pq.1,rev h t.pq.1,rev h r.pq.1]
    have ob:1≤cost b:= by
      unfold cost
      rw [show A a b=1 from rev h s.qy.1,h.loopless,t.qy.1,one_mul]
      have:=h.binary d b
      omega
    have val:∑ z, cost z=common A a b + common A a c + common A a d:= by
      simp only [cost,mul_add,sum_add_distrib,←cross h]
    rw [op,val,(flip h s.qy).2] at q
    linarith! only [q,ob,ub c (w.run i).2.1 t.dq,ub d ad r.dq]
  have line (z:V) (hz:z∈B):A a z≤cost z:= by
    have l:1≤A b z + A c z + A d z:=w.three h (i+1) hz
    rcases h.binary a z with e|e <;> simp [cost,e,l]
  have low:∑ z∈B, A a z=8:=w.col h i
  have eq:=(sum_eq_sum_iff_of_le line).mp
    (le_antisymm (sum_le_sum line) (total.trans low.ge)) v hv
  change A a v + A b v + A c v + A d v≤2
  have k:=h.binary d v
  have nb:=h.binary b v
  have nc:=h.binary c v
  rcases h.binary a v with e|e
  · have next:=w.run (i+1)
    have q:=(step h t next.2).2.2.2.1
    by_contra! no
    have d0:A d v=0:=q v (.inr ⟨(mem_blueNeighbors.mp hv).1,by omega,by omega⟩)
    omega
  unfold cost at eq
  rw [e,one_mul] at eq
  omega

end Arc
end

section
def bit (x i:ℕ):=(x.testBit i).toNat

def ok4 (a b c d:ℕ):Bool:=0 < a+b+c && a+b+c+d≤2

def grow:ℕ→List ℕ
  | 0 => [0]
  | k+1 => (grow k).flatMap fun x => [2*x,2*x+1] |>.filter fun y =>
      k < 3 || ok4 (bit y 0) (bit y 1) (bit y 2) (bit y 3)

def words (n:ℕ):=(grow n).filter fun x =>
  (List.range n).all fun i => ok4 (bit x i) (bit x ((i+1)%n))
    (bit x ((i+2)%n)) (bit x ((i+3)%n))

def hits (n x:ℕ):=((List.range n).map (bit x)).sum
def marked (x:ℕ):Bool:=bit x 0 + bit x 1 == 2

theorem small:([3,4,5,6,7].map fun n => (words n).filter marked) =
      [[],[3],[],[],[19]]∧(words 7).all (fun x => hits 7 x == 3):= by
  decide +kernel

variable {A:M} {p v:V} {n:ℕ} {f:ℕ→V} (h:Avoid A) (w:Arc A p f n)
include h w
namespace Arc

theorem line (hv:v∈blueNeighbors A p) (j m:ℕ):
    ∃ x∈grow m, ∀ i < m, (bit x i:ℤ)=A (f (j+i)) v:= by
  induction m generalizing j with
  | zero => exact ⟨0,by simp [grow],by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,bx⟩:=ih (j+1)
    let e:=(A (f j) v).toNat
    let y:=2*x+e
    have e2:e < 2:= by have:=h.binary (f j) v; unfold e; omega
    have l (i:ℕ) (hi:i < k+1):(bit y i:ℤ)=A (f (j+i)) v:= by
      unfold bit y
      rw [Nat.testBit_two_pow_mul_add x (i:=1) e2]
      cases i with
      | zero =>
        rcases h.binary (f j) v with t|t <;> simp [e,t]
      | succ i =>
        rw [ite_eq_right (by omega),Nat.succ_sub_one,show j+i.succ=j+1+i by omega]
        exact bx i (by omega)
    refine ⟨y,?_,l⟩
    rw [grow,List.mem_flatMap]
    refine ⟨x,hx,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · rcases h.binary (f j) v with t|t <;> simp [y,e,t]
    by_cases b:k < 3
    · simp [b]
    rw [Bool.or_eq_true]
    right
    have h₀:=l 0 (by omega)
    rw [Nat.add_zero] at h₀
    have:=l 1 (by omega)
    have:=l 2 (by omega)
    have:=l 3 (by omega)
    have:=w.three h j hv
    have:=w.four h j hv
    simp only [ok4,Bool.and_eq_true,decide_eq_true_eq]
    constructor <;> omega

omit h in
theorem modEq (i:ℕ):f (i%n)=f i:= by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have:=w.len
    by_cases lt:i<n
    · rw [Nat.mod_eq_of_lt lt]
    rw [← Nat.sub_add_cancel (by omega:n≤ i),Nat.add_mod_right,w.period]
    exact ih _ (by omega)

theorem word (hv:v∈blueNeighbors A p):
    ∃ x∈words n, ∀ i < n, (bit x i:ℤ)=A (f i) v:= by
  obtain ⟨x,hx,t⟩:=w.line h hv 0 n
  simp only [Nat.zero_add] at t
  refine ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr ?_⟩,t⟩
  intro i hi
  have b (j:ℕ):(bit x (j%n):ℤ)=A (f j) v:= by
    rw [t _ (Nat.mod_lt _ (by have:=w.len; omega)),w.modEq]
  have:=t i (List.mem_range.mp hi)
  have:=b (i+1)
  have:=b (i+2)
  have:=b (i+3)
  have:=w.three h i hv
  have:=w.four h i hv
  simp only [ok4,Bool.and_eq_true,decide_eq_true_eq]
  constructor <;> omega

end Arc
end

section
variable {A:M} {p q y u v:V} {f:ℕ→V} {n:ℕ} (h:Avoid A)

namespace Arc
variable (w:Arc A p f n)
include h w

theorem exterior:((blueNeighbors A p).card:ℤ)=19:= by
  rw [blueCard h,(w.run 0).1.dp]
  decide

theorem tip (i:ℕ):∃ v∈blueNeighbors A p, A (f i) v=1∧A (f (i+1)) v=1 ∧
    ∀ z∈blueNeighbors A p, A (f i) z=1→A (f (i+1)) z=1→ z=v:= by
  have t:=(w.run i).1
  obtain ⟨x,ne,bx,ax,pages⟩:=nextPage h t.qy (rev h t.pq.1) (rev h t.py.1)
  have px:A p x=0:=(h.binary _ _).resolve_right fun r => by
    have big:=Basic.k4_deg h t.pq.1 t.py.1 r t.qy.1 bx ax
    rw [t.dp,t.dq,t.dy] at big
    have:=(ranges h).low x
    omega
  refine ⟨x,mem_blueNeighbors.mpr ⟨ne,px⟩,ax,bx,fun z hz az bz => ?_⟩
  have e:=mem_redCommon.mpr ⟨bz,az⟩
  rw [pages,mem_insert,mem_singleton] at e
  exact e.resolve_left (mem_blueNeighbors.mp hz).1.symm

theorem overlap (i:ℕ):
    ∑ z∈blueNeighbors A p, A (f i) z * A (f (i+1)) z=1:= by
  obtain ⟨v,hv,a,b,e⟩:=w.tip h i
  rw [sum_eq_single_of_mem v hv,a,b,one_mul]
  intro z hz ne
  rcases h.binary (f i) z with r|r
  · rw [r,zero_mul]
  rcases h.binary (f (i+1)) z with t|t
  · rw [t,mul_zero]
  exact (ne (e z hz r t)).elim

theorem pair (i j:ℕ) (ne:f i≠f j):
    ∑ z∈blueNeighbors A p, A (f i) z * A (f j) z≤4:= by
  have a:=(w.run i).1
  have b:=(w.run j).1
  have ub:common A (f i) (f j)≤5:= by
    rcases h.binary (f i) (f j) with r|r
    · have:=blueBound h ne r
      rw [a.dy,b.dy] at this
      omega
    exact (h.red_cap _ _ r).trans (by decide)
  have k:=sum_le_sum_of_subset_of_nonneg (f:= fun z => A (f i) z * A (f j) z)
    (subset_univ (insert p (blueNeighbors A p))) (fun z _ _ => by
      rcases h.binary (f i) z with r|r <;> rcases h.binary (f j) z with s|s <;> simp [r,s])
  rw [sum_insert (by simp),rev h a.py.1,rev h b.py.1,←cross h] at k
  linarith! only [ub,k]

theorem balance (k:ℕ) (eq:(words n).all (fun x => hits n x == k)=true):
    (n:ℤ)*8=19*k:= by
  have row (v:V) (hv:v∈blueNeighbors A p):∑ i∈range n, A (f i) v=k:= by
    obtain ⟨x,hx,t⟩:=w.word h hv
    have a:=beq_iff_eq.mp (List.all_eq_true.mp eq x hx)
    rw [←a,hits,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
    exact sum_congr rfl fun i hi => (t i (mem_range.mp hi)).symm
  have s:=sum_congr rfl row
  rw [sum_comm,sum_const,nsmul_eq_mul,w.exterior h] at s
  simpa only [w.col h,sum_const,card_range,nsmul_eq_mul] using s

theorem long:8≤n:= by
  obtain ⟨v,hv,a,b,_⟩:=w.tip h 0
  obtain ⟨x,hx,t⟩:=w.word h hv
  have low:=w.len.1
  change A (f 1) v=1 at b
  have ax:=t 0 (by omega)
  have bx:=t 1 (by omega)
  have markedX:x∈(words n).filter marked:= by
    refine List.mem_filter.mpr ⟨hx,?_⟩
    rw [a] at ax
    rw [b] at bx
    norm_num at ax bx
    simp [marked,ax,bx]
  by_contra! short
  interval_cases n
  · rw [show (words 3).filter marked=[] by decide +kernel] at markedX; contradiction
  · have:=w.balance h 2 (by decide +kernel)
    norm_num at this
  · rw [show (words 5).filter marked=[] by decide +kernel] at markedX; contradiction
  · rw [show (words 6).filter marked=[] by decide +kernel] at markedX; contradiction
  have:=w.balance h 3 small.2
  norm_num at this

end Arc

/-- All 19 exterior vertices are retained, including repeated words. -/
structure Profile (A:M) (p:V) (f:ℕ→V) (n:ℕ) (x:V→ℕ):Prop where
  arc:Arc A p f n
  len:8≤n
  rows:((blueNeighbors A p).card:ℤ)=19
  realizes:∀ v∈blueNeighbors A p, x v∈words n ∧
    ∀ i < n, (bit (x v) i:ℤ)=A (f i) v
  columns:∀ i < n, ∑ v∈blueNeighbors A p, (bit (x v) i:ℤ)=8
  adjacent:∀ i < n, ∑ v∈blueNeighbors A p,
    (bit (x v) i:ℤ) * bit (x v) ((i+1)%n)=1
  bound:∀ i < n, ∀ j < n, i≠j→∑ v∈blueNeighbors A p,
    (bit (x v) i:ℤ) * bit (x v) j≤4

/-- At lengths 8 through 11 the number of heavier rows is 7, 15, 4, 12
respectively. At 12 there is one more six-hit row than four-hit rows. -/
theorem Profile.quota {x:V→ℕ} (w:Profile A p f n x):
    let c:=n*8/19
    let count (k:ℕ):=(((blueNeighbors A p).filter (fun v => hits n (x v)=k)).card:ℤ)
    count (c+1) - count (c-1)=((n*8%19:ℕ):ℤ) ∧
      (n < 12→ count (c-1)=0):= by
  let c:=n*8/19
  have lo:=w.len
  have hi:=w.arc.len.2
  have check:(words n).all (fun u =>
      let r:=n*8/19
      let k:=hits n u
      decide (k≤r+1∧r≤k+1∧(n < 12→ r≤k)))=true:= by
    interval_cases n <;> decide +kernel
  have row (v:V) (hv:v∈blueNeighbors A p):=
    of_decide_eq_true (List.all_eq_true.mp check _ (w.realizes v hv).1)
  have total:∑ v∈blueNeighbors A p, (hits n (x v):ℤ)=(n:ℤ)*8:= by
    simp only [hits,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
    rw [sum_comm]
    rw [sum_congr rfl fun i hi => w.columns i (mem_range.mp hi)]
    simp
  have diff (v:V) (hv:v∈blueNeighbors A p):
      (if hits n (x v)=c+1 then (1:ℤ) else 0) - (if hits n (x v)=c-1 then 1 else 0) =
        hits n (x v) - (c:ℤ):= by
    have:=row v hv
    unfold c
    split_ifs <;> omega
  have e:=sum_congr rfl diff
  rw [sum_sub_distrib,sum_sub_distrib,total,←sum_filter,←sum_filter,sum_const,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,w.rows] at e
  constructor
  · refine e.trans ?_
    unfold c
    omega
  intro lt
  have emp:(blueNeighbors A p).filter (fun v => hits n (x v)=c-1)=∅:= by
    apply filter_eq_empty_iff.mpr
    intro v hv
    have:=(row v hv).2.2 lt
    unfold c
    omega
  simp [←show c=n*8/19 from rfl,emp]

include h in
theorem Arc.toProfile (w:Arc A p f n):∃ x, Profile A p f n x:= by
  classical
  let x (v:V):= if hv:v∈blueNeighbors A p then (w.word h hv).choose else 0
  have line (v:V) (hv:v∈blueNeighbors A p):
      x v∈words n∧∀ i < n, (bit (x v) i:ℤ)=A (f i) v:= by
    unfold x
    rw [dite_eq_left hv]
    exact (w.word h hv).choose_spec
  refine ⟨x,w,w.long h,w.exterior h,line,?_,?_,?_⟩
  · intro i hi
    exact (sum_congr rfl fun v hv => (line v hv).2 i hi).trans (w.col h i)
  · intro i hi
    refine Eq.trans ?_ (w.overlap h i)
    apply sum_congr rfl
    intro v hv
    rw [(line v hv).2 i hi,(line v hv).2 _ (Nat.mod_lt _ (by omega)),w.modEq]
  intro i hi j hj ne
  apply le_trans _ (w.pair h i j fun e => ne (w.distinct hi hj e))
  exact le_of_eq (sum_congr rfl fun v hv => congrArg₂ (· * ·)
    ((line v hv).2 i hi) ((line v hv).2 j hj))
end

section
variable {A:M} {p q y:V} {n:ℕ} {f:ℕ→V}

theorem Arc.shift (w:Arc A p f n) (k:ℕ):Arc A p (fun i => f (k+i)) n:= by
  have pos:=w.len.1
  refine ⟨fun i => by simpa [Nat.add_assoc] using w.run (k+i),?_,
    fun i => by simpa [Nat.add_assoc] using w.period (k+i),w.len⟩
  intro i j hi hj e
  have lt (i:ℕ):=Nat.mod_lt (k+i) (show 0 < n by omega)
  have v:=w.distinct (lt i) (lt j) (by rwa [w.modEq,w.modEq])
  exact (Nat.ModEq.add_left_cancel' k v).eq_of_lt_of_lt hi hj

theorem Arc.mirror (w:Arc A p f n) (h:Avoid A):
    Arc A p (fun i => f (n-1-i%n)) n:= by
  let r (i:ℕ):=n-1-i%n
  have pos:=w.len.1
  have back (i:ℕ):f (r (i+1)+1)=f (r i):= by
    have:=Nat.mod_lt i (show 0 < n by omega)
    unfold r
    rw [←Nat.mod_add_mod]
    by_cases b:i%n+1 < n
    · rw [Nat.mod_eq_of_lt b]
      congr 1
      omega
    rw [show i%n+1=n by omega,Nat.mod_self,show n-1-0+1=0+n by omega,w.period]
    congr 1
    omega
  refine ⟨?_,?_,fun i => by simp only [Nat.add_mod_right],w.len⟩
  · intro i
    have s:=(w.run (r (i+2))).1
    have t:=(w.run (r (i+2))).2
    have b:f (r (i+2)+2)=f (r i):= by
      rw [←w.modEq,show r (i+2)+2=r (i+2)+1+1 by rfl,←Nat.mod_add_mod]
      have z:=w.distinct (Nat.mod_lt (r (i+2)+1) (show 0<n by omega))
        (show r (i+1) < n by unfold r; omega) (by rw [w.modEq,back (i+1)])
      rw [z,w.modEq,back]
    rw [back (i+1)] at s t
    rw [b] at t
    have u:=(w.run (r (i+1))).1
    rw [back] at u
    exact ⟨⟨u.dp,u.dy,u.dq,u.py,u.pq,flip h u.qy⟩,t.1.symm,s.py.1,s.qy.1⟩
  intro i j hi hj e
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
  have:=w.distinct (by omega) (by omega) e
  omega

noncomputable def view (A:M) (p:V) (n:ℕ) (x:V→ℕ) (k:ℕ) (e:Bool):=
  ((blueNeighbors A p).val.map fun v => ∑ i:Fin n,
    bit (x v) ((k + if e then n-1-i.val else i.val)%n) * 2^i.val).sort

def Canonical (A:M) (p:V) (n:ℕ) (x:V→ℕ):=
  ∀ k < n, ∀ e, view A p n x 0 false≤view A p n x k e

theorem canonicalProfile (h:Avoid A) (s:Spoke A p q y):
    ∃ f n x, Profile A p f n x∧Canonical A p n x:= by
  classical
  obtain ⟨f,n,w⟩:=cycle h s
  let uses (g:ℕ→V) (i:Fin n):=g i.val
  let arcs:=univ.filter fun t:Fin n→V => ∃ g, Arc A p g n∧uses g=t
  have mem {g} (a:Arc A p g n):uses g∈arcs:=
    mem_filter.mpr ⟨mem_univ _,g,a,rfl⟩
  let key (t:Fin n→V):=
    ((blueNeighbors A p).val.map fun v => ∑ i:Fin n, (A (t i) v).toNat * 2^i.val).sort
  obtain ⟨t,m,low⟩:=exists_min_image arcs key ⟨_,mem w⟩
  obtain ⟨g,a,rfl⟩:=(mem_filter.mp m).2
  obtain ⟨x,u⟩:=a.toProfile h
  refine ⟨g,n,x,u,?_⟩
  let turn (k:ℕ) (e:Bool) (i:ℕ):=g (k + if e then n-1-i%n else i)
  have eq (k:ℕ) (e:Bool):view A p n x k e=key (uses (turn k e)):= by
    unfold view key
    congr 1
    apply Multiset.map_congr rfl
    intro v hv
    apply sum_congr rfl
    intro i _
    have line:=(u.realizes v hv).2 ((k + if e then n-1-i.val else i.val)%n)
      (Nat.mod_lt _ (by have:=a.len.1; omega))
    rw [a.modEq] at line
    simp only [uses,turn,Nat.mod_eq_of_lt i.isLt,←line,Int.toNat_natCast]
  intro k _ e
  rw [eq,eq,show turn 0 false=g by funext i; simp [turn]]
  apply low
  cases e
  · exact mem (a.shift k)
  exact mem ((a.shift k).mirror h)
end
