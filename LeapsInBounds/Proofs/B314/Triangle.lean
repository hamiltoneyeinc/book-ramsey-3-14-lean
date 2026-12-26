module

public import LeapsInBounds.Proofs.B314.Tiles

@[expose] public section

namespace LeapsInBounds.Proofs.B314.Triangle
open Finset Base
open Basic.Edge (miss miss_nn)
set_option maxHeartbeats 1500000

def Other (A:M) (p q y x:V):=y≠x∧A p x=1∧A q x=1

structure Spoke (A:M) (p q y:V):Prop where
  dp:deg A p=12
  dq:deg A q=11
  dy:deg A y=11
  pq:Full A p q
  py:Full A p y
  qy:Full A q y

abbrev Six:=V×V×V×V×V×V

def Layout (A:M):Six→Prop
  | (a,b,c,x,y,z) => Face A a b c∧Other A b c a x∧Other A c a b y∧Other A a b c z

def score (A:M):Six→ℤ
  | (a,b,c,x,y,z) => ∑ i, if A a i + A b i + A c i=1 then
      A x i * A y i + A y i * A z i + A z i * A x i else 0

def Maximal (A:M) (r:Six):=Layout A r∧∀ t, Layout A t→score A t≤ score A r

variable {A:M} (h:Avoid A) {p q x y z:V}
include h

theorem start (t:Tall A):∃ p q y, Spoke A p q y:= by
  obtain ⟨p,q,f,d,e⟩:=t
  obtain ⟨y,_,_,py,qy,_⟩:=pagePair h f
  obtain ⟨u,v⟩:=rimPage h d (memRim.mpr ⟨f,e⟩) py qy
  obtain ⟨w,g⟩:=memRim.mp u
  exact ⟨p,q,y,d,e,g,f,w,v⟩

/-- The other page is the next full spoke, including when its label is already known. -/
theorem step (s:Spoke A p q y) (e:Other A p q y x):
    Spoke A p x q∧A y x=0∧common A y x=5 ∧
    (∀ z, Other A p y q z∨Other A q y p z→A x z=0) ∧
    ∀ i, A p i=0→A q i=0→A y i=0→A x i=1:= by
  obtain ⟨ne,px,qx⟩:=e
  obtain ⟨u,v⟩:=rimPage h s.dp (memRim.mpr ⟨s.pq,s.dq⟩) px qx
  obtain ⟨w,g⟩:=memRim.mp u
  have blue:A y x=0:=(h.binary _ _).resolve_right fun r => by
    have t:=Basic.k4_deg h s.pq.1 s.py.1 px s.qy.1 qx r
    norm_num [s.dp,s.dq,s.dy,g] at t
  have b:=budget h s.pq s.py.1 s.qy.1 px qx ne blue
  rw [s.dp,s.dq,s.py.2,s.qy.2,w.2,v.2] at b
  have:=deficit_nonnegative h y x
  have:=sum_nonneg (s:=univ) fun z _ => miss_nn A p q y x z
  refine ⟨⟨s.dp,g,s.dq,w,s.pq,flip h v⟩,blue,?_,?_,?_⟩
  · have k:=blue_pair_red_common (A:=A) 2 13 y x ne blue
    norm_num [s.dy,g] at k
    omega
  · intro z hz
    rcases hz with ⟨n,a,c⟩|⟨n,a,c⟩
    · have bz:=pairOther h s.pq s.py s.qy.1 px qx ne blue a c
      exact (crossing h (by rw [s.dp]; decide) s.pq s.py s.qy.1 px qx ne blue a c n bz).1
    have pq:=flip h s.pq
    have bz:=pairOther h pq s.qy s.py.1 qx px ne blue a c
    exact (crossing h (by rw [s.dq]; decide) pq s.qy s.py.1 qx px ne blue a c n bz).1
  intro i pi qi yi
  apply (h.binary _ _).resolve_left
  intro xi
  have k:=single_le_sum (f:= fun z => miss A p q y x z)
    (fun z _ => miss_nn A p q y x z) (mem_univ i)
  rw [show miss A p q y x i=1 from ite_eq_left ⟨pi,qi,yi,xi⟩] at k
  omega

/-- The two costs at a fork and the deficit between its tips share one unit. -/
def cost (A:M) (p q y x:V):=
  15 - deg A x - common A p x - common A q x + deficit 2 13 A y x

theorem fork (f:Face A p q y) (e:Other A p q y x) (g:Other A p y q z):
    A x z=0∧cost A p q y x + cost A p y q z + deficit 2 13 A x z≤1:= by
  obtain ⟨ne,px,qx⟩:=e
  obtain ⟨nz,pz,yz⟩:=g
  have bl:=apart11 h f.da f.db f.dx.ge f.ab.1 f.ax.1 f.bx.1 px qx
  have bz:=pairOther h f.ab f.ax f.bx.1 px qx ne bl pz yz
  obtain ⟨b,t⟩:=crossing h (by rw [f.da]; decide) f.ab f.ax f.bx.1 px qx ne bl pz yz nz bz
  rw [f.da,f.bx.2] at t
  unfold cost
  exact ⟨b,by omega⟩

theorem modes (nt:¬Tall A) (f:Face A p q y) (e:Other A p q y x):
    (deg A x,common A p x,common A q x,common A y x) ∈
      ([(11,2,2,4),(11,2,2,5),(10,2,2,4),(11,1,2,5),(11,2,1,5)]:
        List (ℤ×ℤ×ℤ×ℤ)):= by
  obtain ⟨z,nz,pz,yz,_⟩:=nextPage h f.ax f.ab.1 (rev h f.bx.1)
  have t:=(fork h f e (show Other A p y q z from ⟨nz,pz,yz⟩)).2
  obtain ⟨ne,px,qx⟩:=e
  have bl:=apart11 h f.da f.db f.dx.ge f.ab.1 f.ax.1 f.bx.1 px qx
  have k:=blue_pair_red_common (A:=A) 2 13 y x ne bl
  norm_num [f.dx] at k
  have:=(pageCap h nt f.da f.db f.ab f.ax.1 f.bx.1 f.dx.ge px qx ne).2.1
  have:=(pageCap h nt f.da f.dx f.ax f.ab.1 (rev h f.bx.1) f.db.ge pz yz nz).2.1
  have:=h.red_cap _ _ px
  have:=h.red_cap _ _ qx
  have:=h.red_cap _ _ pz
  have:=h.red_cap _ _ yz
  have:=deficit_nonnegative h y x
  have:=deficit_nonnegative h q z
  have:=deficit_nonnegative h x z
  unfold cost at t
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

theorem maximal (nt:¬Tall A):∃ r, Maximal A r:= by
  classical
  obtain ⟨a,b,c,f⟩:=faceRequired h nt
  obtain ⟨x,nx,bx,cx,_⟩:=nextPage h f.bx (rev h f.ab.1) (rev h f.ax.1)
  obtain ⟨y,ny,cy,ay,_⟩:=nextPage h (flip h f.ax) (rev h f.bx.1) f.ab.1
  obtain ⟨z,nz,az,bz,_⟩:=nextPage h f.ab f.ax.1 f.bx.1
  let S:=univ.filter (Layout A)
  have mem (r:Six):r∈S↔Layout A r:= by simp [S]
  have ne:S.Nonempty:=
    ⟨(a,b,c,x,y,z),(mem _).mpr ⟨f,⟨nx,bx,cx⟩,⟨ny,cy,ay⟩,⟨nz,az,bz⟩⟩⟩
  obtain ⟨r,m,t⟩:=exists_max_image S (score A) ne
  exact ⟨r,(mem _).mp m,fun v hv => t v ((mem _).mpr hv)⟩

omit h in
theorem upper32_of_triangles
    (wheel:∀ {A:M}, Avoid A→∀ {p q y}, Spoke A p q y→False)
    (face:∀ {A:M}, Avoid A→¬Tall A→∀ {r}, Maximal A r→False):
    LeapsInBounds.BookRamsey.UpperBound 3 14 32:= by
  apply upperBound_of_no_avoiding (r:=2) (b:=13) (by decide) (by decide)
  intro A h
  by_cases t:Tall A
  · obtain ⟨_,_,_,s⟩:=start h t
    exact wheel h s
  obtain ⟨_,r⟩:=maximal h t
  exact face h t r
