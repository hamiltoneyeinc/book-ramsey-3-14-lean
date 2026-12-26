module
public import LeapsInBounds.Proofs.B314.Sparse
public import LeapsInBounds.Proofs.B314.SearchGuide
public import LeapsInBounds.Proofs.B314.EightPropagate

public section
namespace LeapsInBounds.Proofs.B314.Search.Sparse
open Finset Base Triangle Triangle.Star
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def index (p : Label) : Eight.Index where
  l := List.ofFn p
  len := by simp
  full := by
    apply Finset.eq_univ_of_forall
    intro v
    rw [List.mem_toFinset,List.mem_ofFn]
    exact ⟨p.symm v,p.apply_symm_apply v⟩
  nodup := List.nodup_ofFn.mpr p.injective

theorem point (p : Label) (i : V) : (index p).pt i.val = p i := by
  change ((List.ofFn p)[i.val]?).getD 0 = p i
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  rfl

theorem sameCode (p : Label) (s : Finset V) : (index p).code s = bits p s := by
  induction s using Finset.induction_on with
  | empty => simp [Eight.Index.zero,bits,slots,Packed.pack]
  | @insert x s _ ih =>
    have e : (index p).pt (p.symm x).val = x := (point p _).trans (p.apply_symm_apply x)
    have one : (index p).code {x} = bits p {x} := by
      have q := (index p).one (p.symm x).isLt
      rw [e] at q
      simp [q,bits,slots,Packed.pack]
    rw [←singleton_union,←Eight.Index.union,←bitsUnion,one,ih]

theorem loaded {A : M} (h : Avoid A) (p : Label) (l : List V) :
    Eight.Valid (index p) A (load (board A p l)) := by
  induction l with
  | nil => exact Eight.validBlank h _
  | cons a l ih =>
    let j := p.symm a
    have eq : (bits p {a}).log2 / 6 = j.val := by
      rw [show bits p {a} = 64^j.val by simp [bits,slots,Packed.pack,j],
        show (64:ℕ)^j.val = 2^(6*j.val) by rw [pow_mul];rfl,Nat.log2_two_pow]
      omega
    change Eight.Valid _ _ (Eight.fixRow (load (board A p l))
      ((bits p {a}).log2 / 6) (bits p (redNeighbors A a)))
    rw [eq]
    apply Eight.Valid.fixed h ih j.isLt
    rw [point,sameCode]
    simp [j]

variable {s : Board} {k d n : ℕ} {ts : List Board}

theorem safe (v : Live k s) (m u : Nat) : Eight.refute m (load s) u = false := by
  obtain ⟨A,r,p,l,h,_,_,_,_,rfl⟩ := v
  exact Eight.refuteOK h (loaded h p l) m u

theorem rowOK (v : Live k s) (j : Nat) : ∃ t ∈ row s j, Live k t := by
  obtain ⟨A,r,p,l,h,nt,best,hr,eq,rfl⟩ := v
  unfold row
  dsimp only
  split
  · exact ⟨_,List.mem_cons_self,A,r,p,l,h,nt,best,hr,eq,rfl⟩
  next nz =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,not_or,not_not,not_le] at nz
    let x := p ⟨j,nz.1⟩
    have label : 64^j = bits p {x} := by simp [bits,slots,x,Packed.pack]
    have fresh := nz.2
    rw [label,fixed_eq,Nat.and_comm,test,List.mem_toFinset] at fresh
    obtain ⟨q,b,u,ord⟩ := relabel A p l x
    rw [label,b,u]
    refine ⟨board A q (x::l),child h fresh ?_,A,r,q,x::l,h,nt,best,hr,eq,rfl⟩
    obtain ⟨f,w,lo,hi⟩ := space h q l x
    have a := contains h ord univ f lo hi
    rw [univ_inter,univ_inter,←everything q,←w] at a
    refine List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,?_,a⟩,?_⟩
    · have := (ranges h).low x
      have := (ranges h).high x
      have := card_redNeighbors h x
      simp only [List.mem_cons,List.not_mem_nil]
      omega
    rw [known_eq h,bitsUnion]
    congr 1
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

theorem unpush {xs : List Board} (a : Dead k (push xs ts))
    (ok : Live k s → ∃ t ∈ xs, Live k t) : Dead k (s::ts) := by
  rw [app] at a
  intro t ht v
  rcases List.mem_cons.mp ht with rfl|e
  · obtain ⟨u,m,w⟩ := ok v
    exact a _ (List.mem_append_left _ m) w
  exact a _ (List.mem_append_right _ e) v

theorem back (a : Dead k (advance k n d ts)) : Dead k ts := by
  induction n generalizing d ts with
  | zero => exact a
  | succ n ih =>
    cases ts with
    | nil => exact fun _ e => nomatch e
    | cons s ts =>
      rw [advance] at a
      dsimp only at a
      split at a
      · exact unpush (ih a) (fun v => tick_ok v _)
      split at a
      · split at a
        next e =>
          intro t ht v
          rcases List.mem_cons.mp ht with rfl|m
          · rw [safe v] at e
            contradiction
          exact ih a _ m v
        exact a
      exact unpush (ih a) (fun v => rowOK v _)

theorem undo {q : List Board} (e : advance k n d ts = q) (h : Dead k q) : Dead k ts :=
  back (n:=n) (d:=d) (by rwa [e])

theorem finish (e : advance k n d ts = []) : Dead k ts :=
  undo e (fun _ m => nomatch m)
