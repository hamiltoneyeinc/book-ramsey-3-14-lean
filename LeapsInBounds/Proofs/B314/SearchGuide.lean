module
public import LeapsInBounds.Proofs.B314.SearchRoot

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Packed Finset Base Triangle
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Live (k:ℕ) (s:Board):Prop:=
  ∃ (A:M) (r:Six) (p:Label) (l:List V), Avoid A∧¬Tall A∧
    Ranked A (priority A) r∧priority A r<36∧priority A r=k∧s=board A p l

def Dead (k:ℕ) (ts:List Board):=∀ s∈ts, ¬Live k s
def solved (k:ℕ):=¬Live k (seed k)

variable {s:Board} {k d n:ℕ} {ts:List Board}

theorem tick_ok (v:Live k s) (d:ℕ):
    ∃ t∈tick k d s, Live k t:= by
  obtain ⟨A,r,p,l,h,nt,best,hr,rfl,rfl⟩:=v
  have self:Live (priority A r) (board A p l):=⟨A,r,p,l,h,nt,best,hr,rfl,rfl⟩
  have lim:Capped A (band (priority A r)).toNat:= by
    intro t ht
    apply (best.1.2 t ht).trans
    rw [scoreBand hr (listed hr)]
    omega
  unfold tick
  dsimp only
  split
  · exact ⟨_,List.mem_cons_self,self⟩
  next u e =>
    have m:=List.mem_of_getElem? e
    rw [joint_ok h nt best hr m]
    split
    · exact ⟨_,List.mem_cons_self,self⟩
    split
    · exact ⟨_,List.mem_cons_self,self⟩
    next f =>
      have a:u∈pending (board A p l):=List.mem_filter.mpr ⟨m,by simpa using f⟩
      rw [List.all_eq_true.mp (capacity (p:=p) (l:=l) h nt lim) u a]
      split
      · exact ⟨_,List.mem_cons_self,self⟩
      split
      · exact ⟨_,List.mem_cons_self,self⟩
      next =>
        obtain ⟨q,x,v⟩:=extend (p:=p) (l:=l) h nt lim a
        exact ⟨_,v,A,r,q,x::l,h,nt,best,hr,rfl,rfl⟩

theorem app (xs ts:List Board):push xs ts=xs++ts:= by
  unfold push
  split <;> rfl

theorem back (h:Dead k (run k n d ts)):Dead k ts:= by
  induction n generalizing d ts with
  | zero => exact h
  | succ n ih =>
    cases ts with
    | nil => exact fun _ e => nomatch e
    | cons s ts =>
      rw [run,app] at h
      intro t ht v
      rcases List.mem_cons.mp ht with rfl|e
      · obtain ⟨u,m,w⟩:=tick_ok v (d%256)
        exact ih h u (List.mem_append_left _ m) w
      exact ih h _ (List.mem_append_right _ e) v

theorem done (e:run k n d ts=[]):Dead k ts:=
  back (n:=n) (d:=d) (by rw [e]; exact fun _ h => nomatch h)

theorem solved_of_dead (e:Dead k [seed k]):solved k:=
  e _ List.mem_cons_self

def splitDone (k i j:ℕ):Prop:=∃ t, branch k i j=some t∧¬Live k t

theorem branch_ok {i j:ℕ} (e:((branch k i j).map fun t => run k n d [t])=some []):
    splitDone k i j:= by
  obtain ⟨t,m,v⟩:=Option.map_eq_some_iff.mp e
  exact ⟨t,m,done v _ List.mem_cons_self⟩

theorem rewind {q:List Board} (e:run k n d ts=q) (h:Dead k q):Dead k ts:=
  back (n:=n) (d:=d) (by rwa [e])
