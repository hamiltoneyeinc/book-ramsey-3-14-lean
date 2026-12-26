module
public import LeapsInBounds.Proofs.B314.EightFrame
public import LeapsInBounds.Proofs.B314.EightRows

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def candidates (q:List ℕ) (t c d:ℕ) :=
  (reduced q t).flatMap fun m =>
    let a:=wt (m &&& left)
    let b:=wt (m &&& right)
    if a>1 || b>1 then [] else
    (colours4.filter fun s =>
      let k:=3+wt m+wt s
      a+wt (s &&& c)≤1 && b+wt (s &&& d)≤1 && k≤12 &&
        14 ≤ k+2*wt s && checks t m k &&
        gate t m (if t==73 then 0 else 4) (if t==73 then 1 else 5) (9+wt c) k (1+a+wt (s &&& c)) &&
        gate t m (if t==73 then 6 else 2) (if t==73 then 5 else 1) (9+wt d) k (1+b+wt (s &&& d))).map (m,·)

variable {A:M} {p a u z v:V} {f:ℕ→V} {x:V→ℕ} {l s:List V}
  (h:Avoid A) (w:Profile A p f 8 x) (o:Order (blueNeighbors A p) l) (r:l.map x=a8)
  (os:SpareOrder A p f 8 s)

include h w o r
theorem misses (hz:z∈blueNeighbors A p) (ez:Unique (blueNeighbors A p) x z)
    (mz:x z∈[73,148]) (hu:u∈blueNeighbors A p) (mu:x u∈[204,153]):A z u=0:=by
  obtain ⟨i,hi,m⟩:∃ i<4,mark 8 (x u) i:=by
    rcases List.mem_cons.mp mu with e|e
    · exact ⟨2,by decide,by rw [e];decide⟩
    exact ⟨3,by decide,by rw [List.mem_singleton.mp e];decide⟩
  have check:[204,153].all fun t => (List.range 4).all fun j => !mark 8 t j ||
      (rows 8 a8 j t).all fun y => [73,148].all fun v => y.1 &&& mask (· == v) a8 == 0 := by
    decide +kernel
  have b:=List.all_eq_true.mp (List.all_eq_true.mp check _ mu) _ (List.mem_range.mpr hi)
  simp only [m,Bool.not_true,Bool.false_or] at b
  rw [←r] at b
  have none:=beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp b _
    (member h w o hu (by omega : i < 8) m)) _ mz)
  change adj A l u &&& mask (· == x z) (l.map x)=0 at none
  have eq:=entry o u hz ez
  rw [none,red,h.symm u z] at eq
  rcases h.binary z u with a|a
  · exact a
  rw [a] at eq
  contradiction

include os
theorem admits (ha:a∈blueNeighbors A p) (hu:u∈blueNeighbors A p)
    (e:x a=51) (g:x u=102) (al:adj A l a=left) (ur:adj A l u=right)
    (hz:z∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (m:(x z=73 ∧ x v=148) ∨ (x z=148 ∧ x v=73))
    (az:A a z=1) (uz:A u z=1) (b:A z v=0)
    (low:14≤deg A z+2*(wt (adj A s z):ℤ)) {q:List ℕ}
    (hit:q.all fun i => i<8 && (x z).testBit i) :
    realRow A l s z∈candidates q (x z) (adj A s a) (adj A s u):=by
  have unique {y:V} (hy:y∈blueNeighbors A p) (c:lone (x y)):Unique (blueNeighbors A p) x y:=by
    obtain ⟨v,_,eq,t⟩:=pick o r c
    rwa [t y hy eq.symm]
  have ea:=unique ha (by rw [e];decide +kernel)
  have eu:=unique hu (by rw [g];decide +kernel)
  have mz:x z∈[73,148]:=by simp;omega
  have ez:=unique hz (by rcases m with p|p <;> rw [p.1] <;> decide +kernel)
  have ev:=unique hv (by rcases m with p|p <;> rw [p.2] <;> decide +kernel)
  have line (y:V) (hy:y∈l):(force (x y) → red A z y) ∧ (ban (x y) → !red A z y):=by
    have mem:=(o.mem y).mp hy
    simp only [force,ban,Bool.or_eq_true,beq_iff_eq,red,Bool.not_eq_true',beq_eq_false_iff_ne]
    constructor
    · rintro (f|f)
      · rw [ea y mem (f.trans e.symm),rev h az]
      rw [eu y mem (f.trans g.symm),rev h uz]
    intro m'
    by_cases ey:x y∈[204,153]
    · rw [misses h w o r hz ez mz mem ey];decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ey
    rcases (show x y=x z ∨ x y=x v by omega) with f|f
    · rw [ez y mem f,h.loopless];decide
    rw [ev y mem f,b];decide
  have sm:=(parts (l:=l) h w os hz)
  have eq:=(extra h w o hz).2
  rw [←sm] at eq
  have facts:mass 8 (x z)=3 ∧ dot 8 (x z) (x a)=1 ∧ dot 8 (x z) (x u)=1:=by
    rcases m with p|p <;> rw [p.1,e,g] <;> decide +kernel
  have C:=both h w o os hz ha
  have D:=both h w o os hz hu
  rw [al,facts.2.1,comm h z a] at C
  rw [ur,facts.2.2,comm h z u] at D
  have Z:=load h o z
  rw [(w.arc.load h hz).1] at Z
  have:=h.red_cap _ _ az
  have:=h.red_cap _ _ uz
  have:= (ranges h).high z
  refine List.mem_flatMap.mpr ⟨adj A l z,included h w o r hz line hit (by omega),?_⟩
  dsimp only
  have ca:wt (adj A l z &&& left)+wt (adj A s z &&& adj A s a)≤1:=by omega
  have cb:wt (adj A l z &&& right)+wt (adj A s z &&& adj A s u)≤1:=by omega
  rw [ite_eq_right (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)]
  refine List.mem_map.mpr ⟨adj A s z,List.mem_filter.mpr ⟨tint4 os _,?_⟩,rfl⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨ca,cb⟩,by omega⟩,by omega⟩,checkCost h w o r hz (by omega)⟩,?_⟩,?_⟩
  · have oa:=options h w o r os (by decide : 0<8) (by rw [e];decide) ha (by simp [e])
    obtain ⟨t,t'⟩:=atMark h w ha (by decide : 0<8) (by rw [e];decide)
    obtain ⟨lo,_,p0,p1,p4,p5,_⟩:=w.tight h 0 _ ha t t'
    rcases m with m|m
    · simp only [m.1,beq_self_eq_true,ite_true]
      rw [←m.1]
      apply gateOK h w o r p0 p1 (flip h (w.arc.run 0).1.qy) lo hz az
      all_goals first | decide | rw [←dig w hz,m.1];decide | omega
    simp only [m.1,show ((148:ℕ)==73)=false by decide,Bool.false_eq_true,ite_false]
    rw [←m.1]
    apply gateOK h w o r p4 p5 (flip h (w.arc.run 4).1.qy) lo hz az
    all_goals first | decide | rw [←dig w hz,m.1];decide | omega
  have ou:=options h w o r os (by decide : 1<8) (by rw [g];decide) hu (by simp [g])
  obtain ⟨t,t'⟩:=atMark h w hu (by decide : 1<8) (by rw [g];decide)
  obtain ⟨lo,_,p1,p2,p5,p6,_⟩:=w.tight h 1 _ hu t t'
  rcases m with m|m
  · simp only [m.1,beq_self_eq_true,ite_true]
    rw [←m.1]
    apply gateOK h w o r p6 p5 (w.arc.run 5).1.qy lo hz uz
    all_goals first | decide | rw [←dig w hz,m.1];decide | omega
  simp only [m.1,show ((148:ℕ)==73)=false by decide,Bool.false_eq_true,ite_false]
  rw [←m.1]
  apply gateOK h w o r p2 p1 (w.arc.run 1).1.qy lo hz uz
  all_goals first | decide | rw [←dig w hz,m.1];decide | omega

abbrev eligible (r t:Row) :=
  11+wt (r.1 &&& t.1)+wt (r.2 &&& t.2) ≤ wt r.1+wt r.2+wt t.1+wt t.2

def partners (c d:ℕ) (r:Row) :=
  (candidates [2,4,7] 148 c d).filter fun t => decide (eligible r t)

omit r in
theorem fitPair (hz:z∈blueNeighbors A p) (hv:v∈blueNeighbors A p)
    (j:x z=73) (n:x v=148) (b:A z v=0):
    eligible (realRow A l s z) (realRow A l s v) := by
  have cz:=both h w o os hz hv
  have dz:=(extra h w o hz).2
  have dv:=(extra h w o hv).2
  rw [←parts h w os hz,j,show mass 8 73=3 by decide] at dz
  rw [←parts h w os hv,n,show mass 8 148=3 by decide] at dv
  rw [j,n,show dot 8 73 148=0 by decide +kernel] at cz
  have:=blueBound h (show z≠v from fun eq => by rw [eq,n] at j;contradiction) b
  unfold eligible realRow
  dsimp only
  omega

/-- The eight-wheel problem after fixing the contacts at
positions zero and one and the candidate rows at words 73 and 148. -/
def Live (A:M) (p:V) (f:ℕ→V) (x:V→ℕ) (l s:List V) (a u z v:V) :=
  Frame A p f x l s a u ∧ z∈blueNeighbors A p ∧ v∈blueNeighbors A p ∧
  x z=73 ∧ x v=148 ∧ A z v=0 ∧
  realRow A l s z∈candidates [0,3,6] 73 (adj A s a) (adj A s u) ∧
  realRow A l s v∈partners (adj A s a) (adj A s u) (realRow A l s z)

omit w o r os in
theorem reduceSpoke {q y:V} (sp:Spoke A p q y) :
    ∃ f x l s a u z v,Live A p f x l s a u z v := by
  obtain ⟨f,x,l,w,o,r⟩:=eight_of_spoke h sp
  obtain ⟨t,s,a,u,m⟩:=normalize h w o r
  obtain ⟨_,ot,rt,os,ha,hu,e,g,al,ur,k⟩:=m
  obtain ⟨z,hz,v,hv,j,n,az,av,uz,uv,b,cz,cv⟩:=centre h w ot rt os ha hu e g k
  refine ⟨f,x,t,s,a,u,z,v,⟨w,ot,rt,os,ha,hu,e,g,al,ur,k⟩,hz,hv,j,n,b,?_,?_⟩
  · have c:=admits h w ot rt os ha hu e g al ur hz hv (.inl ⟨j,n⟩) az uz b cz
      (q:=[0,3,6]) (by rw [j];decide)
    rwa [j] at c
  have c:=admits h w ot rt os ha hu e g al ur hv hz (.inr ⟨n,j⟩) av uv (rev h b) cv
    (q:=[2,4,7]) (by rw [n];decide)
  rw [n] at c
  exact List.mem_filter.mpr ⟨c,decide_eq_true (fitPair h w ot os hz hv j n b)⟩

end LeapsInBounds.Proofs.B314.Triangle.Star.Eight

namespace LeapsInBounds.Proofs.B314
open Triangle Star.Eight

abbrev EightCases := ∀ {A:M}, Avoid A → ∀ {p f x l s a u z v}, Live A p f x l s a u z v → False

theorem noSpoke_of_eight (close : EightCases) {A:M} (h:Avoid A) {p q y:V}
    (sp:Spoke A p q y) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩:=reduceSpoke h sp
  exact close h r
