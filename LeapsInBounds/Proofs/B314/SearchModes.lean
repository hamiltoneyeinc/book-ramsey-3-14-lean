module
public import LeapsInBounds.Proofs.B314.SearchBoard
public import LeapsInBounds.Proofs.B314.CensusCover

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Finset Base Triangle Triangle.Cover
open Basic.Edge (cross)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {A:M} {p:Label} {a b c x y z:V} {l:List V}

def single (A:M) (a b c:V):=redNeighbors A a \ (redNeighbors A b∪redNeighbors A c)
def noneOf (A:M) (a b c:V):=univ \ (redNeighbors A a∪redNeighbors A b∪redNeighbors A c)

theorem sizes (h:Avoid A) (nt:¬Tall A)
    (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y) (ez:Other A a b c z):
    (Cover.fee (mode A a b c x)≤0 →
      (single A a b c∩redNeighbors A x).card=3 ∧
      (single A b c a∩redNeighbors A x).card=1 ∧
      (single A c a b∩redNeighbors A x).card=1) ∧
    ((single A a b c∩redNeighbors A x).card,(single A b c a∩redNeighbors A x).card,
      (single A c a b∩redNeighbors A x).card,(noneOf A a b c∩redNeighbors A x).card) ∈
      ([(2,1,1,5),(3,1,1,4),(2,1,1,4),(3,0,1,5),(3,1,0,5)]:List (ℕ×ℕ×ℕ×ℕ)):= by
  obtain ⟨u,v,w,d,e,_⟩:=arrange h f ex ey ez
  have sm (g:Row→ℤ):=(e.map g).sum_eq
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] at sm
  have da:=sm fun t => t.1.1 * t.2.1
  have db:=sm fun t => t.1.2.1 * t.2.1
  have dc:=sm fun t => t.1.2.2 * t.2.1
  have dx:=sm fun t => t.2.1
  have bin (i:V):(if A x i=1 then (1:ℤ) else 0)=A x i:= by
    rcases h.binary x i with e|e <;> simp [e]
  have sa:=sm fun t => if t.1=(1,0,0) then t.2.1 else 0
  have sb:=sm fun t => if t.1=(0,1,0) then t.2.1 else 0
  have sc:=sm fun t => if t.1=(0,0,1) then t.2.1 else 0
  have sd:=sm fun t => if t.1=(0,0,0) then t.2.1 else 0
  simp [row,join,base,block,Function.comp_def,←cross h] at da db dc dx sa sb sc sd
  have tally (s:Finset V):((s∩redNeighbors A x).card:ℤ) =
      ∑ i, if i∈s then A x i else 0:= by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [←sum_congr (s₁:=s) rfl (fun i _ => bin i),sum_boole]
    congr 2
    ext i
    simp [mem_redNeighbors]
  have ca:((single A a b c∩redNeighbors A x).card:ℤ)=(u.map fun t => t.1).sum:= by
    rw [←sa,tally]
    apply sum_congr rfl
    intro i _
    rcases h.binary b i with r|r <;> rcases h.binary c i with s|s <;>
      simp [single,mem_redNeighbors,r,s]
  have cb:((single A b c a∩redNeighbors A x).card:ℤ)=(v.map fun t => t.1).sum:= by
    rw [←sb,tally]
    apply sum_congr rfl
    intro i _
    rcases h.binary a i with r|r <;> rcases h.binary c i with s|s <;>
      simp [single,mem_redNeighbors,r,s]
  have cc:((single A c a b∩redNeighbors A x).card:ℤ)=(w.map fun t => t.1).sum:= by
    rw [←sc,tally]
    apply sum_congr rfl
    intro i _
    rcases h.binary a i with r|r <;> rcases h.binary b i with s|s <;>
      simp [single,mem_redNeighbors,r,s]
  have cd:((noneOf A a b c∩redNeighbors A x).card:ℤ)=(d.map fun t => t.1).sum:= by
    rw [←sd,tally]
    apply sum_congr rfl
    intro i _
    rcases h.binary a i with r|r <;> rcases h.binary b i with s|s <;>
      rcases h.binary c i with t|t <;> simp [noneOf,mem_redNeighbors,r,s,t]
  have m:=modes h nt (f.rotate h) ex
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,deg] at m ⊢
  constructor
  · dsimp [Cover.fee,mode]
    omega
  rcases m with e|e|e|e|e
  · left; exact ⟨by omega,by omega,by omega,by omega⟩
  · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩

theorem freeGroup (h:Avoid A) (f:Face A a b c) (ex:Other A b c a x)
    (ey:Other A c a b y) (ez:Other A a b c z)
    (ha:a∈l) (hb:b∈l) (hc:c∈l) (r:V) (hr:r∈redNeighbors A x \ l.toFinset):
    r∈single A a b c∨r∈single A b c a∨r∈single A c a b∨r∈noneOf A a b c:= by
  obtain ⟨rx,nr⟩:=mem_sdiff.mp hr
  have xy:=(pair h f ex ey).1
  have zx:=rev h (pair h ((f.rotate h).rotate h) ez ex).1
  have ab:=onlyPages h f.ab f.ax.1 f.bx.1 ez.2.1 ez.2.2 ez.1 (z:=r)
  have ac:=onlyPages h f.ax f.ab.1 (rev h f.bx.1) ey.2.2 ey.2.1 ey.1 (z:=r)
  have bc:=onlyPages h f.bx (rev h f.ab.1) (rev h f.ax.1) ex.2.1 ex.2.2 ex.1 (z:=r)
  have no (u:V) (e:A x u=0):r≠u:= by
    rintro rfl
    have:=mem_redNeighbors.mp rx
    omega
  have ne (u:V) (e:u∈l):r≠u:= fun q => nr (List.mem_toFinset.mpr (q.symm ▸ e))
  simp only [single,noneOf,mem_sdiff,mem_union,mem_univ,true_and,mem_redNeighbors]
  rcases h.binary a r with u|u <;> rcases h.binary b r with v|v <;>
    rcases h.binary c r with w|w <;> simp [u,v,w]
  · exact (bc v w).elim (ne _ ha) (no _ (h.loopless _))
  · exact (ac u w).elim (ne _ hb) (no _ xy)
  · exact (ab u v).elim (ne _ hc) (no _ zx)
  exact (ab u v).elim (ne _ hc) (no _ zx)

theorem tipDomain (h:Avoid A) (nt:¬Tall A)
    (f:Face A a b c) (ex:Other A b c a x) (ey:Other A c a b y) (ez:Other A a b c z)
    (ha:a∈l) (hb:b∈l) (hc:c∈l) (u:Prefix A p l x)
    (F:Finset V) (strict:Bool) (ok:strict→Cover.fee (mode A a b c x)≤0)
    (lo:redNeighbors A x \ l.toFinset⊆F)
    (hi:∀ i∈F, i∉insert x l.toFinset):
    bits p (redNeighbors A x)∈domains (board A p l) (bits p F)
      (known (board A p l) (bits p {x})) (bits p (redNeighbors A a))
      (bits p (redNeighbors A b)) (bits p (redNeighbors A c)) strict:= by
  let R:=redNeighbors A x
  let Q:=quota (board A p l) (bits p F) (known (board A p l) (bits p {x}))
  let B (s:Finset V):=Q (bits p s)
  let Y:=known (board A p l) (bits p {x})
  let P (k:ℕ×ℕ×ℕ×ℕ):=
    (B (single A a b c) k.1).flatMap fun i =>
    (B (single A b c a) k.2.1).flatMap fun j =>
    (B (single A c a b) k.2.2.1).flatMap fun m =>
    (B (noneOf A a b c) k.2.2.2).map fun n => Y ||| i ||| j ||| m ||| n
  let d (s:Finset V):=(s∩R).card
  have mem:bits p R∈P (d (single A a b c),d (single A b c a),
      d (single A c a b),d (noneOf A a b c)):= by
    have pick:= fun s => contains h u s F lo hi
    refine List.mem_flatMap.mpr ⟨_,pick _,List.mem_flatMap.mpr ⟨_,pick _,
      List.mem_flatMap.mpr ⟨_,pick _,List.mem_map.mpr ⟨_,pick _,?_⟩⟩⟩⟩
    simp only [Y,known_eq h,bitsUnion]
    congr 1
    ext r
    simp only [R,mem_union,mem_inter,mem_sdiff]
    by_cases rk:r∈l.toFinset
    · simp [rk]
    by_cases rx:r∈redNeighbors A x
    · have:=freeGroup h f ex ey ez ha hb hc r (mem_sdiff.mpr ⟨rx,rk⟩)
      simp [rk,rx]
      tauto
    simp [rx]
  have e:=(sizes h nt f ex ey ez).2
  change (d _,d _,d _,d _)∈_ at e
  simp only [domains,everything p,bitsUnion,bitsCut]
  split
  next v =>
    change bits p R∈P (3,1,1,4)
    have t:= (sizes h nt f ex ey ez).1 (ok v)
    change d _=3 ∧ d _=1 ∧ d _=1 at t
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
    rw [t.1,t.2.1,t.2.2,show d (noneOf A a b c)=4 by omega] at mem
    exact mem
  change bits p R∈P (2,1,1,5) ++ P (3,1,1,4) ++ P (2,1,1,4) ++ P (3,0,1,5) ++ P (3,1,0,5)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  simp only [List.mem_append]
  rcases e with q|q|q|q|q <;> rw [q] at mem <;> simp only [mem,or_true,true_or]
