module
public import LeapsInBounds.Proofs.B314.TightRow

public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open Finset Base Triangle Triangle.Star Sparse
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A : M} {p : Label} {l : List V} {s : Board} {g : Eight.Board}
  {u : Page} {n k d m : ℕ} {ts : List Board}

def Valid (A : M) (l : List V) (s : Board) (g : Eight.Board) :=
  ∀ q : Label, s = board A q l → Eight.Valid (index q) A g

theorem computed (h : Avoid A) (nt : ¬Tall A) (lim : Capped A n) (p : Label)
    (l : List V) (m d : ℕ) :
    ∃ b, propagate n (board A p l) m d (load (board A p l)) = some b ∧ Valid A l (board A p l) b := by
  obtain ⟨b,e,_⟩ := propagateOK (l:=l) h nt lim (loaded h p l) m d
  refine ⟨b,e,?_⟩
  intro q w
  rw [w] at e
  obtain ⟨c,f,v⟩ := propagateOK (l:=l) h nt lim (loaded h q l) m d
  rwa [Option.some.inj (e.symm.trans f)]

theorem branchOK (h : Avoid A) (nt : ¬Tall A) (lim : Capped A n)
    (v : Valid A l (board A p l) g) (e : u ∈ pending (board A p l)) :
    ∃ q x, board A q (x::l) ∈ branch n (board A p l) g u := by
  obtain ⟨m,fr⟩ := List.mem_filter.mp e
  obtain ⟨a,ha,b,hb,c,hc,f,rfl⟩ := page h m
  obtain ⟨x,ex,_,ix⟩ := locate (p:=p) h f
  simp only [tip,ix,fixed_eq,beq_iff_eq,Nat.and_comm (bits p {x}),test,List.mem_toFinset] at fr
  obtain ⟨q,bq,xq,ord⟩ := relabel A p l x
  refine ⟨q,x,?_⟩
  have same := fun i e => (show entry A p i = entry A q i from List.map_inj_left.mp bq i e)
  unfold branch
  simp only [bq,same a ha,same b hb,same c hc]
  have idX : other (entry A q a) (entry A q b) (entry A q c) = bits q {x} := by
    rwa [←same _ ha,←same _ hb,←same _ hc,←xq]
  obtain ⟨y,ey,_,iy⟩ := locate (p:=q) h (f.rotate h)
  obtain ⟨z,ez,_,iz⟩ := locate (p:=q) h ((f.rotate h).rotate h)
  obtain ⟨Y,hy,ly⟩ := lower_ok h q l y
  obtain ⟨Z,hz,lz⟩ := lower_ok h q l z
  have ub := bound h lim (show Layout A (a,b,c,x,y,z) from ⟨f,ex,ey,ez⟩)
  have xy := Cover.pair h f ex ey
  have xz := Cover.pair h ((f.reverse h).rotate h)
    (x:=x) (y:=z) ⟨ex.1,ex.2.2,ex.2.1⟩ ⟨ez.1,ez.2.2,ez.2.1⟩
  rw [idX,iy,iz,ly,lz]
  simp only [entry,singleMask]
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨domain h nt f ex ey ez ha hb hc ord (v q bq) _
    (locked h f ex ey ez),?_⟩,rfl⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,counted]
  refine ⟨⟨⟨List.all_eq_true.mpr ?_,decide_eq_true ((monotone (Subset.refl _) hy hz).trans ub)⟩,
    cost_ok h xy.2⟩,?_⟩
  · intro r hr
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hr
    exact cap h fun e => fr (e.symm ▸ m)
  have t := cost_ok (p:=q) (l:=l) h xz.2
  cases e : lookup (board A q l) (bits q {z}) <;> rw [e] at t
  · rfl
  simp only [fits] at t ⊢
  convert t using 1
  simp only [fee]
  congr 2
  omega

theorem ordinaryOK (h : Avoid A) (v : Valid A l (board A p l) g) (j : ℕ) :
    ∃ q l', board A q l' ∈ ordinary (board A p l) g j := by
  unfold ordinary
  dsimp only
  split
  · exact ⟨_,_,List.mem_cons_self⟩
  next nz =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,not_or,not_not,not_le] at nz
    let x := p ⟨j,nz.1⟩
    have label : 64^j = bits p {x} := by simp [bits,slots,x,Packed.pack]
    have fresh := nz.2
    rw [label,fixed_eq,Nat.and_comm,test,List.mem_toFinset] at fresh
    obtain ⟨q,b,u,ord⟩ := relabel A p l x
    rw [label,b,u]
    refine ⟨q,x::l,child h fresh ?_⟩
    obtain ⟨R,F,t⟩ := spaceOK h (v q b) l x
    have a := member h ord t univ
    rw [univ_inter,univ_inter,←everything q] at a
    rw [t.req,t.opt]
    refine List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,?_,a⟩,?_⟩
    · have := (ranges h).low x
      have := (ranges h).high x
      have := card_redNeighbors h x
      simp only [List.mem_cons,List.not_mem_nil]
      omega
    rw [bitsUnion,union_sdiff_of_subset t.subset]

theorem stepOK (v : Live k s) (op z m d : ℕ) : ∃ t ∈ step k op z m d s, Live k t := by
  obtain ⟨A,r,p,l,h,nt,best,hr,rfl,rfl⟩ := v
  have self : Live (priority A r) (board A p l) := ⟨A,r,p,l,h,nt,best,hr,rfl,rfl⟩
  have lim : Capped A (band (priority A r)).toNat := by
    intro t ht
    apply (best.1.2 t ht).trans
    rw [scoreBand hr (listed hr)]
    omega
  obtain ⟨g,eq,w⟩ := computed h nt lim p l m d
  unfold step
  dsimp only
  rw [eq]
  split
  · dsimp only
    split
    · exact ⟨_,List.mem_cons_self,self⟩
    obtain ⟨q,t,m⟩ := ordinaryOK h w (z-1)
    exact ⟨_,m,A,r,q,t,h,nt,best,hr,rfl,rfl⟩
  split
  · exact ⟨_,List.mem_cons_self,self⟩
  next u e =>
    have a := faceOK e
    rw [joint_ok h nt best hr a]
    split
    · exact ⟨_,List.mem_cons_self,self⟩
    split
    · exact ⟨_,List.mem_cons_self,self⟩
    next f =>
      have t : u ∈ pending (board A p l) := List.mem_filter.mpr ⟨a,by simpa using f⟩
      rw [List.all_eq_true.mp (capacity (p:=p) (l:=l) h nt lim) u t]
      split
      · exact ⟨_,List.mem_cons_self,self⟩
      obtain ⟨q,x,e⟩ := branchOK h nt lim w t
      exact ⟨_,e,A,r,q,x::l,h,nt,best,hr,rfl,rfl⟩

theorem back (a : Dead k (advance k n d ts)) : Dead k ts := by
  induction n generalizing d ts with
  | zero => exact a
  | succ n ih =>
    cases ts with
    | nil => exact fun _ e => nomatch e
    | cons s ts =>
      rw [advance] at a
      dsimp only at a
      split at a <;> exact unpush (ih a) (fun v => stepOK v _ _ _ _)

theorem undo {q : List Board} (e : advance k n d ts = q) (h : Dead k q) : Dead k ts :=
  back (n:=n) (d:=d) (by rwa [e])

theorem finish (e : advance k n d ts = []) : Dead k ts :=
  undo e (fun _ m => nomatch m)
