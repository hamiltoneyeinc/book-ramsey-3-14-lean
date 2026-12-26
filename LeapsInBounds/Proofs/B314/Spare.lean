module
public import LeapsInBounds.Proofs.B314.WheelPair

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base Basic.Edge
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A:M} {p u v:V} {f:ℕ→V} {n:ℕ} {x:V→ℕ} (h:Avoid A) (w:Profile A p f n x)

def outside (A:M) (p:V) (f:ℕ→V) (n:ℕ) := redNeighbors A p \ (range n).image f

include h w
theorem outsideSize : (outside A p f n).card=12-n:=by
  have sub:(range n).image f⊆redNeighbors A p:=by
    intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_redNeighbors.mpr (w.arc.run i).1.py.1
  have inj:Set.InjOn f ↑(range n):=fun _ a _ b => w.arc.distinct (mem_range.mp a) (mem_range.mp b)
  rw [outside,card_sdiff_of_subset sub,card_image_of_injOn inj,card_range]
  have:=card_redNeighbors h p
  have:=(w.arc.run 0).1.dp
  omega

theorem off (m:u∈outside A p f n) (i:ℕ):u≠f i ∧ A (f i) u=0:=by
  have ne (j:ℕ):u≠f j:=fun e => (mem_sdiff.mp m).2
    (mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt j (by have:=w.len; omega)),
      (w.arc.modEq _).trans e.symm⟩)
  refine ⟨ne i,(h.binary _ _).resolve_right ?_⟩
  intro r
  let k:=i+(n-1)
  have f1:f (k+1)=f i:=by
    rw [show k+1=i+n by unfold k; have:=w.len; omega,w.arc.period]
  rw [←f1] at r
  obtain ⟨s,t⟩:=w.arc.run k
  exact ((onlyPages h s.pq s.py.1 s.qy.1 t.2.1 t.2.2 t.1
    (mem_redNeighbors.mp (mem_sdiff.mp m).1) r).elim (ne _) (ne _))

/-- A second component of full spokes would contribute two red
neighbours to each exterior vertex, with at most four columns of eight. -/
theorem isolated (m:u∈outside A p f n):u∉rim A p:=by
  let D:=outside A p f n ∩ rim A p
  intro r
  have du:u∈D:=mem_inter.mpr ⟨m,r⟩
  have move {a b:V} (ma:a∈D) (pb:A p b=1) (ab:A a b=1):
      b∈D ∧ Spoke A p b a:=by
    obtain ⟨oa,ra⟩:=mem_inter.mp ma
    have dp:=(w.arc.run 0).1.dp
    obtain ⟨rb,e⟩:=rimPage h dp ra pb ab
    obtain ⟨f,da⟩:=memRim.mp ra
    obtain ⟨g,db⟩:=memRim.mp rb
    refine ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_redNeighbors.mpr pb,?_⟩,rb⟩,dp,db,da,g,f,flip h e⟩
    intro q
    obtain ⟨i,_,rfl⟩:=mem_image.mp q
    exact zero_ne_one ((off h w oa i).2.symm.trans (rev h ab))
  have hit (z:V) (hz:z∈blueNeighbors A p) (a:V) (ma:a∈D):
      ∃ b∈D,b≠a ∧ A b z=1:=by
    obtain ⟨pa,_⟩:=memRim.mp (mem_inter.mp ma).2
    obtain ⟨b,c,ne,pb,ab,pc,ac⟩:=pagePair h pa
    obtain ⟨mb,s⟩:=move ma pb ab
    obtain ⟨y,ay,py,by',_⟩:=nextPage h s.pq s.py.1 s.qy.1
    have t:=step h s (x:=y) ⟨ay,py,by'⟩
    obtain ⟨my,v⟩:=move mb py by'
    obtain ⟨j,bj,pj,yj,_⟩:=nextPage h v.pq v.py.1 v.qy.1
    rcases h.binary b z with bz|bz
    · rcases h.binary y z with yz|yz
      · have d:=step h v (x:=j) ⟨bj,pj,yj⟩
        have ja:j≠a:=by
          rintro rfl
          exact zero_ne_one (t.2.1.symm.trans (rev h yj))
        exact ⟨j,(move my pj yj).1,ja,d.2.2.2.2 z (mem_blueNeighbors.mp hz).2 yz bz⟩
      exact ⟨y,my,ay.symm,yz⟩
    exact ⟨b,mb,(red_ne h ab).symm,bz⟩
  have cap:(D.card:ℤ)≤4:=by
    have:=card_le_card (inter_subset_left (s₁:=outside A p f n) (s₂:=rim A p))
    have:=outsideSize h w
    have:=w.len
    unfold D
    omega
  have cost (z:V) (hz:z∈blueNeighbors A p):2≤cnt A D z:=by
    obtain ⟨a,ma,_,e⟩:=hit z hz u du
    obtain ⟨b,mb,ne,g⟩:=hit z hz a ma
    have low:=sum_le_sum_of_subset_of_nonneg (f:=fun i => A i z)
      (insert_subset mb (singleton_subset_iff.mpr ma)) (fun i _ _ => by have:=h.binary i z; omega)
    rw [sum_pair ne,e,g] at low
    exact low
  have t:=sum_le_sum cost
  rw [sum_const,nsmul_eq_mul,w.rows,cnt_blue h,sum_congr rfl
    (show ∀ z∈D,deg A z-common A p z-A p z=8 by
      intro z hz
      obtain ⟨⟨a,b⟩,c⟩:=memRim.mp (mem_inter.mp hz).2
      omega),sum_const,nsmul_eq_mul] at t
  omega
