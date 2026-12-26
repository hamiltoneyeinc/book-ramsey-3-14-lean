module
public import LeapsInBounds.Proofs.B314.EightLimit

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 1000000

def tag (x:V→ℕ) (g:V→Bool) (z:V):=2*x z+(g z).toNat

def tags : List ℕ → ℕ → List ℕ
  | [],_ => []
  | i::r,m => (2*i+(m.testBit 0).toNat)::tags r (m/64)

theorem tagEq (x:V→ℕ) (g:V→Bool) (l:List V):
    tags (l.map x) (mask g l)=l.map (tag x g):=by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons,tags,mask,tag,Nat.testBit_zero]
    rw [show (64 * mask g l + (g y).toNat) / 64 = mask g l by cases g y <;> simp; omega,
      ih]
    cases g y <;> simp <;> omega

theorem arrangeTwo (x:V→ℕ) (g h:V→Bool) (s:Multiset V) (r:List ℕ)
    (e:s.map x=r) : ∃ t:List V, (t:Multiset V)=s ∧ t.map x=r ∧
    sorted r (mask g t) ∧ sorted (tags r (mask g t)) (mask h t) := by
  obtain ⟨l,m,d,f⟩:=arrange x g s r e
  let y:=tag x g
  obtain ⟨t,a,b,c⟩:=arrange y h s (l.map y) (by rw [←m,Multiset.map_coe])
  have xx:t.map x=r:=by
    have q:=congrArg (List.map (· / 2)) b
    have id:(fun u => u/2) ∘ y=x:=by
      funext z; simp only [Function.comp_apply,y,tag]
      cases g z <;> simp; omega
    rwa [List.map_map,List.map_map,id,d] at q
  have masks:mask g t=mask g l:=by
    let j (u:ℕ):=decide (u%2=1)
    have id:j ∘ y=g:=by
      funext z; simp only [Function.comp_apply,y,tag,j]
      rcases Bool.eq_false_or_eq_true (g z) with u|u <;> simp [u]
    simpa only [mapped,id] using congrArg (mask j) b
  refine ⟨t,a,xx,by rwa [masks],?_⟩
  rw [masks,←d,tagEq]
  exact c

variable {A:M} {p a u:V} {f:ℕ→V} {x:V→ℕ} {l s:List V}
  (h:Avoid A) (w:Profile A p f 8 x) (o:Order (blueNeighbors A p) l) (r:l.map x=a8)

variable (q:SpareOrder A p f 8 s)

def colours4 := colours ++ colours.map (262144+·)

include q in
theorem tint4 (g:V→Bool):mask g s∈colours4:=by
  obtain ⟨i,j,k,n,e⟩:∃ i j k n,s=[i,j,k,n]:=by
    have:=q.2
    rcases s with _|⟨i,_|⟨j,_|⟨k,_|⟨n,_|_⟩⟩⟩⟩ <;> simp_all
  rw [e];simp only [mask]
  cases g i <;> cases g j <;> cases g k <;> cases g n <;> decide

include h w o r q
theorem options {i:ℕ} (hi:i<8) (m:mark 8 (x a) i) (ha:a∈blueNeighbors A p)
    (key:x a∈[51,102,204,153]):
    (adj A l a,wt (adj A s a))∈rows 8 a8 i (x a) ∧ wt (adj A s a)≤2 ∧
    deg A a=9+(wt (adj A s a):ℤ) := by
  have t:=member h w o ha hi m
  rw [r] at t
  have v:=parts (l:=l) h w q ha
  have d:=(extra h w o ha).2
  rw [←v] at d
  change (adj A l a,(actual A p 8 x l a).2)∈_ at t
  rw [←v] at t
  have eq:=load h o a
  rw [(w.arc.load h ha).1] at eq
  have:=noHigh h w o r ha key
  obtain ⟨s,t'⟩:=atMark h w ha hi m
  have:= (w.tight h _ _ ha s t').2.1
  have:=beq_iff_eq.mp (List.all_eq_true.mp (show [51,102,204,153].all
      (fun z => mass 8 z == 4) by decide +kernel) _ key)
  exact ⟨t,by omega,by omega⟩

def left := ([2,7,8,15,16].map (fun i => 64^i : ℕ→ℕ)).sum
def right := ([3,5,7,13,15].map (fun i => 64^i : ℕ→ℕ)).sum
def caps : List (ℕ×ℕ) := [(1,4160),(65,4096),(65,4097),(65,266240)]

omit h w o r q in
theorem fixedRows {m n i j:ℕ} (a:(m,i)∈rows 8 a8 0 51) (b:(n,j)∈rows 8 a8 1 102)
    (x:sorted a8 m) (y:sorted (tags a8 m) n) :
    m=left ∧ n=right := by
  have t:(rows 8 a8 0 51).all fun p => !sorted a8 p.1 ||
      (rows 8 a8 1 102).all fun q => !sorted (tags a8 p.1) q.1 ||
      (p.1==left && q.1==right) := by decide +kernel
  have p:=List.all_eq_true.mp t _ a
  simp only [x,Bool.not_true,Bool.false_or] at p
  simpa [y] using List.all_eq_true.mp p _ b

omit h w o r q in
theorem fixedSpare {m n:ℕ} (a:m∈colours4) (b:n∈colours4)
    (x:sorted [0,0,0,0] m) (y:sorted (tags [0,0,0,0] m) n)
    (s:wt m≤2) (t:wt n≤2) (u:3+wt (m &&& n)≤wt m+wt n) :
    (m,n)∈caps := by
  have c:colours4.all fun c => colours4.all fun d =>
      !(sorted [0,0,0,0] c && sorted (tags [0,0,0,0] c) d && wt c≤2 && wt d≤2 &&
        3+wt (c &&& d)≤wt c+wt d) || decide ((c,d)∈caps) := by decide +kernel
  simpa [x,y,s,t,u] using List.all_eq_true.mp (List.all_eq_true.mp c _ a) _ b

def Frame (A:M) (p:V) (f:ℕ→V) (x:V→ℕ) (l s:List V) (a u:V) :=
  Profile A p f 8 x ∧ Order (blueNeighbors A p) l ∧ l.map x=a8 ∧ SpareOrder A p f 8 s ∧
  a∈blueNeighbors A p ∧ u∈blueNeighbors A p ∧ x a=51 ∧ x u=102 ∧
  adj A l a=left ∧ adj A l u=right ∧ (adj A s a,adj A s u)∈caps

omit q in
theorem normalize : ∃ t s a u,Frame A p f x t s a u := by
  obtain ⟨a,ha,e,ea⟩:=pick o r (show lone 51 by decide +kernel)
  obtain ⟨u,hu,g,eu⟩:=pick o r (show lone 102 by decide +kernel)
  obtain ⟨t,m,v,b,c⟩:=arrangeTwo x (red A a) (red A u) _ a8
    (show (blueNeighbors A p).val.map x=a8 by rw [←o.same,Multiset.map_coe,r])
  have ot:Order (blueNeighbors A p) t:=⟨m,by simpa [a8] using congrArg List.length v⟩
  have ord:(outside A p f 8).val.map (fun _ => (0:ℕ))=([0,0,0,0]:List ℕ):=by
    rw [Multiset.map_const',show (outside A p f 8).val.card=4 from outsideSize h w]
    rfl
  obtain ⟨s,ms,vs,bs,cs⟩:=arrangeTwo (fun _ => 0) (red A a) (red A u) _ [0,0,0,0] ord
  have os:SpareOrder A p f 8 s:=⟨ms,by simpa using congrArg List.length vs⟩
  have oa:=options h w ot v os (by decide : 0<8) (by rw [e];decide) ha (by simp [e])
  have ou:=options h w ot v os (by decide : 1<8) (by rw [g];decide) hu (by simp [g])
  rw [e] at oa
  rw [g] at ou
  obtain ⟨al,ur⟩:=fixedRows oa.1 ou.1 b c
  refine ⟨t,s,a,u,w,ot,v,os,ha,hu,e,g,al,ur,
    fixedSpare (tint4 os _) (tint4 os _) bs cs oa.2.1 ou.2.1 ?_⟩
  have q:=both h w ot os ha hu
  rw [al,ur,e,g,show dot 8 51 102=2 by decide,
    show wt (left &&& right)=2 by decide +kernel] at q
  have ne:a≠u:=fun t => by rw [t,g] at e;contradiction
  rcases h.binary a u with ab|ab
  · have:=blueBound h ne ab
    omega
  have:=h.red_cap a u ab
  omega

omit h w o r q in
private theorem arr (i j k l:ℤ) (i':i=0∨i=1) (j':j=0∨j=1) (k':k=0∨k=1) (l':l=0∨l=1)
          (d:i=1→j=1→False) (p:k=1→i=1→False) (q:k=1→j=1→False)
          (r:l=1→i=1→False) (s:l=1→j=1→False): i+j+(k+l-k*l)≤1:=by
        grind

omit q o r in
theorem distinctSpares {y z:V} (hu:u∈blueNeighbors A p) (e:A y z=1) (g:A y u=1) (t:A z u=1)
    {i:ℕ} (a:A (f i) y=1) (b:A (f i) z=1)
    {v:V} (m:v∈outside A p f 8) (l:A v y=1) (j:A v z=1):False:=by
  have ne:u≠f i:=fun eq => by
    have r:=(w.arc.run i).1.py.1
    rw [←eq,(mem_blueNeighbors.mp hu).2] at r
    contradiction
  have d:=twoPages h e g t (rev h a) (rev h b) ne
  rcases onlyPages h d g t (rev h a) (rev h b) ne (rev h l) (rev h j) with rfl|rfl
  · exact zero_ne_one ((mem_blueNeighbors.mp hu).2.symm.trans (mem_redNeighbors.mp (mem_sdiff.mp m).1))
  have p:=(w.arc.run i).1
  exact isolated h w m (memRim.mpr ⟨p.py,p.dy⟩)

theorem centre (ha:a∈blueNeighbors A p) (hu:u∈blueNeighbors A p)
    (e:x a=51) (g:x u=102) (k:(adj A s a,adj A s u)∈caps) :
    ∃ z∈blueNeighbors A p, ∃ v∈blueNeighbors A p, x z=73 ∧ x v=148 ∧
      A a z=1 ∧ A a v=1 ∧ A u z=1 ∧ A u v=1 ∧ A z v=0 ∧
      14≤deg A z+2*(wt (adj A s z):ℤ) ∧ 14≤deg A v+2*(wt (adj A s v):ℤ) := by
  obtain ⟨a₀,_,a',ea⟩:=pick o r (show lone 51 by decide +kernel)
  obtain ⟨u₀,_,u',eu⟩:=pick o r (show lone 102 by decide +kernel)
  have ea' := ea _ ha (e.trans a'.symm)
  have eu' := eu _ hu (g.trans u'.symm)
  subst a₀ u₀
  obtain ⟨z,hz,j,ez⟩:=pick o r (show lone 73 by decide +kernel)
  obtain ⟨v,hv,m,ev⟩:=pick o r (show lone 148 by decide +kernel)
  have az:=(contact h w o r ha hz ez (i:=0) (by rw [e,j];decide +kernel)).1
  have av:=(contact h w o r ha hv ev (i:=0) (by rw [e,m];decide +kernel)).1
  have uz:=(contact h w o r hu hz ez (i:=1) (by rw [g,j];decide +kernel)).1
  have uv:=(contact h w o r hu hv ev (i:=1) (by rw [g,m];decide +kernel)).1
  have cz:=bound h w o r ha hu hz hv ea eu ev az uz (k:=227) (by rw [e,g,j,m];decide +kernel)
  have cv:=bound h w o r ha hu hv hz ea eu ez av uv (k:=62) (by rw [e,g,m,j];decide +kernel)
  rw [h.symm v z] at cv
  have nz:=spareMass h w hz
  have nv:=spareMass h w hv
  rw [j,show mass 8 73=3 by decide] at nz
  rw [m,show mass 8 148=3 by decide] at nv
  have blue:A z v=0:=by
    apply (h.binary z v).resolve_right
    intro zv
    have ne:a≠u:=fun t => by rw [t,g] at e;contradiction
    have fz:=twoPages h zv (rev h az) (rev h av) (rev h uz) (rev h uv) ne
    let B:=outside A p f 8
    have line (y:V) (hy:y∈B):
        A y z+A y v+Arc.reach A a u y ≤ 1:=by
      have dis:A y z=1 → A y v=1 → False:=by
        intro q t
        have d:=mem_redNeighbors.mp (mem_sdiff.mp hy).1
        rcases onlyPages h fz (rev h az) (rev h av) (rev h uz) (rev h uv) ne
          (rev h q) (rev h t) with rfl|rfl
        · exact zero_ne_one ((mem_blueNeighbors.mp ha).2.symm.trans d)
        exact zero_ne_one ((mem_blueNeighbors.mp hu).2.symm.trans d)
      have p0:=distinctSpares h w hv az av zv (i:=0)
        (by rw [←dig w ha,e];decide) (by rw [←dig w hz,j];decide) hy
      have p1:=distinctSpares h w hz av az (rev h zv) (i:=4)
        (by rw [←dig w ha,e];decide) (by rw [←dig w hv,m];decide) hy
      have p2:=distinctSpares h w hv uz uv zv (i:=6)
        (by rw [←dig w hu,g];decide) (by rw [←dig w hz,j];decide) hy
      have p3:=distinctSpares h w hz uv uz (rev h zv) (i:=2)
        (by rw [←dig w hu,g];decide) (by rw [←dig w hv,m];decide) hy
      unfold Arc.reach
      rw [h.symm a y,h.symm u y]
      exact arr _ _ _ _ (h.binary y z) (h.binary y v) (h.binary y a) (h.binary y u)
        dis p0 p1 p2 p3
    have r4:3≤∑ y∈B,Arc.reach A a u y:=by
      have low:=of_decide_eq_true (List.all_eq_true.mp (show caps.all fun c =>
        decide (3 ≤ wt (c.1 ||| c.2)) by decide +kernel) _ k)
      change 3≤wt (adj A s a ||| adj A s u) at low
      have t:=Int.ofNat_le.mpr low
      rw [adj,adj,join,weight q] at t
      refine t.trans (le_of_eq (sum_congr rfl ?_))
      intro y _
      rw [Arc.reach,←rd h,←rd h]
      cases red A a y <;> cases red A u y <;> decide
    have t:=sum_le_sum line
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,show B.card=4 from w.outsideSize h] at t
    have:= (ranges h).high z
    have:= (ranges h).high v
    have f:=(add_le_add_right r4 _).trans t
    unfold B at f
    rw [eq_sub_of_add_eq nz,eq_sub_of_add_eq nv] at f
    omega
  have W (u:V):(wt (adj A s u):ℤ)=∑ y∈outside A p f 8,A y u:=by
    simp only [adj,weight q,rd h,h.symm u]
  refine ⟨z,hz,v,hv,j,m,az,av,uz,uv,blue,?_⟩
  rw [W,W]
  constructor <;> omega
