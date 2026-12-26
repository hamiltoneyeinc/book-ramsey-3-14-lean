module
public import LeapsInBounds.Proofs.B314.Wheel

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Arc
open Finset Base
open Basic.Edge (cross)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {A:M} {p u v z:V} {n:ℕ} {f:ℕ→V} (h:Avoid A) (w:Arc A p f n)

def spend (A:M) (f:ℕ→V) (u:V) (i:ℕ) (z:V):=
  (A (f i) z + A (f (i+1)) z)*A u z

include h w
theorem load (hu:u∈blueNeighbors A p):
    (∑ z∈blueNeighbors A p,A u z)=deg A u-common A p u ∧
    5≤∑ z∈blueNeighbors A p,A u z:= by
  have e:(∑ z∈blueNeighbors A p,A u z)=deg A u-common A p u:= by
    simpa [cnt,(mem_blueNeighbors.mp hu).2] using cnt_blue h {u} p
  have:=blueBound h (mem_blueNeighbors.mp hu).1 (mem_blueNeighbors.mp hu).2
  have:=(w.run 0).1.dp
  exact ⟨e,by omega⟩

theorem spent (i:ℕ) (a:A (f i) u=1) (b:A (f (i+1)) u=1):
    ∑ z∈blueNeighbors A p,spend A f u i z≤common A (f i) u+common A (f (i+1)) u-2:= by
  have t:=(w.run i).1
  have cut {x y:V} (xy:A x y=1) (oy:A p y=1) (yu:A y u=1):
      ∑ z∈blueNeighbors A p,A x z*A u z≤common A x u-1:= by
    have s:=sum_le_sum_of_subset_of_nonneg (f:=fun z => A x z*A u z)
      (subset_univ (insert y (blueNeighbors A p))) (fun z _ _ => by
        rcases h.binary x z with v|v <;> rcases h.binary u z with q|q <;> simp [v,q])
    rw [sum_insert (by simp [oy]),xy,rev h yu,←cross h] at s
    linarith! only [s]
  simp only [spend,add_mul,sum_add_distrib]
  linarith! only [cut (rev h t.qy.1) t.pq.1 b,cut t.qy.1 t.py.1 a]

theorem upper (i:ℕ) (a:A (f i) u=1) (b:A (f (i+1)) u=1):
    ∑ z∈blueNeighbors A p,spend A f u i z≤2:= by
  have:=w.spent h i a b
  have:=h.red_cap _ _ a
  have:=h.red_cap _ _ b
  omega

theorem gap {u:V} (r:ℕ) (z:V) (hz:z∈blueNeighbors A p):
    A u z≤spend A f u r z+spend A f u (r+4) z+A (f (r+2)) z*A (f (r+3)) z ∧
      0≤A (f (r+2)) z*A (f (r+3)) z:= by
  have x:=w.three h r hz
  have y:=w.three h (r+3) hz
  rw [show r+3+1=r+4 by rfl,show r+3+2=r+5 by rfl] at y
  have:=h.binary (f r) z
  have:=h.binary (f (r+1)) z
  have:=h.binary (f (r+4)) z
  have:=h.binary (f (r+5)) z
  unfold spend
  rw [show r+4+1=r+5 by rfl]
  rcases h.binary u z with l|l <;> rcases h.binary (f (r+2)) z with m|m <;>
    simp only [l,m,mul_zero,mul_one,one_mul,zero_mul] <;> have:=h.binary (f (r+3)) z <;> omega

theorem triple (e:n=12) (hu:u∈blueNeighbors A p) (i:ℕ)
    (a:A (f i) u=1) (b:A (f (i+1)) u=1)
    (c:A (f (i+4)) u=1) (d:A (f (i+5)) u=1)
    (j:A (f (i+8)) u=1) (k:A (f (i+9)) u=1):False:= by
  subst n
  let s:=spend A f u
  let g (r:ℕ) (z:V):=A (f (r+2)) z*A (f (r+3)) z
  have line (z:V) (hz:z∈blueNeighbors A p):
      2*A u z≤ s i z+s (i+4) z+s (i+8) z+g i z+g (i+4) z+g (i+8) z:= by
    have cyc:s (i+8+4) z=s i z:= by
      unfold s spend
      rw [show i+8+4=i+12 by rfl,show i+12+1=i+1+12 by omega,w.period,w.period]
    have x:=w.gap h (u:=u) i z hz
    have y:=w.gap h (u:=u) (i+4) z hz
    have t:=w.gap h (u:=u) (i+8) z hz
    change A u z≤s (i+8) z+s (i+8+4) z+g (i+8) z ∧ 0≤g (i+8) z at t
    rw [cyc] at t
    rw [show i+4+4=i+8 by rfl] at y
    change A u z≤s i z+s (i+4) z+g i z ∧ 0≤g i z at x
    change A u z≤s (i+4) z+s (i+8) z+g (i+4) z ∧ 0≤g (i+4) z at y
    have:=h.binary u z
    omega
  have bound:=sum_le_sum line
  simp only [sum_add_distrib,←mul_sum] at bound
  have mid (r:ℕ):∑ z∈blueNeighbors A p,g r z=1:=w.overlap h (r+2)
  have lm:=(w.load h hu).2
  have s1:=w.upper h i a b
  have s2:=w.upper h (i+4) c d
  have s3:=w.upper h (i+8) j k
  rw [mid,mid,mid] at bound
  unfold s at bound
  linarith! only [lm,s1,s2,s3,bound]

theorem flank (hu:u∈blueNeighbors A p)
    (i j:ℕ) (a:A (f i) u=1) (b:A (f (i+1)) u=1)
    (k:V) (pk:A p k=1) (jk:A (f j) k=1) (ku:A k u=1)
    (rows:∀ z∈blueNeighbors A p,1≤A (f i) z+A (f (i+1)) z+A (f j) z ∧
      A (f i) z+A (f (i+1)) z+A (f j) z≤2):
    5≤common A p u ∧ (common A p u≤5 → ∀ z∈blueNeighbors A p, A u z=1 →
      A (f i) z+A (f (i+1)) z+A (f j) z=1):= by
  let B:=blueNeighbors A p
  let g (v:V):=spend A f u i v+A (f j) v*A u v
  have line (v:V) (hv:v∈B):A u v≤g v:= by
    have:=(rows v hv).1
    unfold g spend
    rcases h.binary u v with q|q <;> simp only [q,mul_zero,mul_one] <;> omega
  have up:∑ v∈B,g v≤deg A u-5:= by
    have t:=(w.run j).1
    have ne:f j≠u:= by
      intro eq
      have:=t.py.1
      rw [eq,(mem_blueNeighbors.mp hu).2] at this
      contradiction
    have:=(rows u hu).2
    have blue:=blueBound h ne (by have:=h.binary (f j) u; omega)
    rw [t.dy] at blue
    have bound:=sum_le_sum_of_subset_of_nonneg (f:=fun v => A (f j) v*A u v)
      (subset_univ (insert k B)) (fun v _ _ => by
        rcases h.binary (f j) v with x|x <;> rcases h.binary u v with y|y <;> simp [x,y])
    rw [sum_insert (by simp [B,pk]),jk,rev h ku,←cross h] at bound
    unfold g B
    rw [sum_add_distrib]
    unfold B at bound
    linarith only [bound,blue,w.upper h i a b]
  have low:=(w.load h hu).1
  have lo:=sum_le_sum line
  unfold B at up lo
  refine ⟨by linarith! only [low,lo,up],?_⟩
  intro e z hz uz
  have t:=(sum_eq_sum_iff_of_le line).mp (le_antisymm lo (up.trans (by linarith! only [low,e]))) z hz
  simpa [g,spend,uz] using t.symm

/-- Two marks four slots apart exhaust the exterior degree budget. -/
theorem doubleMark (hu:u∈blueNeighbors A p) (i:ℕ)
    (a:A (f i) u=1) (b:A (f (i+1)) u=1)
    (c:A (f (i+4)) u=1) (d:A (f (i+5)) u=1):
    10≤deg A u ∧ deg A u-common A p u=5 ∧
    Full A (f i) u ∧ Full A (f (i+1)) u ∧ Full A (f (i+4)) u ∧ Full A (f (i+5)) u ∧
    ∀ z∈blueNeighbors A p, A u z=spend A f u i z+spend A f u (i+4) z+
      A (f (i+2)) z*A (f (i+3)) z:= by
  have cmp (z:V) (hz:z∈blueNeighbors A p):=(w.gap h (u:=u) i z hz).1
  have up:=sum_le_sum cmp
  rw [sum_add_distrib,sum_add_distrib,w.overlap h (i+2)] at up
  obtain ⟨eq,lo⟩:=w.load h hu
  have t:=w.spent h i a b
  have r:=w.spent h (i+4) c d
  rw [show i+4+1=i+5 by rfl] at r
  have:=h.red_cap _ _ a
  have:=h.red_cap _ _ b
  have:=h.red_cap _ _ c
  have:=h.red_cap _ _ d
  have high:=(w.flank h hu i (i+2) a b _ (w.run i).1.pq.1
    (w.run (i+1)).1.qy.1 b (fun z hz => by
      have:=w.four h i hz
      have:=h.binary (f (i+3)) z
      exact ⟨w.three h i hz,by omega⟩)).1
  refine ⟨by omega,?_,⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩,?_⟩
  all_goals try linarith!
  apply (sum_eq_sum_iff_of_le cmp).mp
  rw [sum_add_distrib,sum_add_distrib,w.overlap h (i+2)]
  linarith!

theorem rimCount (e:n=12) (u:V):∑ i∈range n,A (f i) u=common A p u:= by
  have all:(range n).image f=redNeighbors A p:= by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩:=mem_image.mp hz
      exact mem_redNeighbors.mpr (w.run i).1.py.1
    rw [card_image_of_injOn (fun _ x _ y eq =>
      w.distinct (mem_range.mp x) (mem_range.mp y) eq),card_range]
    have:=card_redNeighbors h p
    have:=(w.run 0).1.dp
    omega
  rw [←sum_image (f:=fun z => A z u) (fun _ x _ y eq => w.distinct (mem_range.mp x) (mem_range.mp y) eq),all]
  unfold redNeighbors common
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases h.binary p i with q|q <;> simp [q]

theorem splitCommon (u v:V):
    (∑ i∈range n,A (f i) u*A (f i) v) +
      (∑ z∈blueNeighbors A p,A u z*A v z)≤common A u v:= by
  have ds:Disjoint ((range n).image f) (blueNeighbors A p):= by
    refine disjoint_left.mpr fun x hx hz => ?_
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact zero_ne_one ((mem_blueNeighbors.mp hz).2.symm.trans (w.run i).1.py.1)
  have t:=sum_le_sum_of_subset_of_nonneg (f:=fun z => A u z*A v z)
    (subset_univ ((range n).image f∪blueNeighbors A p)) (fun z _ _ => by
      rcases h.binary u z with a|a <;> rcases h.binary v z with b|b <;> simp [a,b])
  rw [sum_union ds,sum_image (fun _ x _ y eq => w.distinct (mem_range.mp x) (mem_range.mp y) eq),
    ←cross h] at t
  simpa only [h.symm u,h.symm v] using t

end LeapsInBounds.Proofs.B314.Triangle.Arc
