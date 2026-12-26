module
public import LeapsInBounds.Proofs.B314.Triangle
public import LeapsInBounds.Proofs.B314.Search

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

section
/-- No ordering of the three corners or of the success modes is assumed. -/
def Ranked (A:M) (rank:Six→ℕ) (r:Six):=
  Maximal A r∧∀ t, Layout A t→score A t=score A r→ rank r≤rank t

variable {A:M} {rank:Six→ℕ} {r t:Six}

theorem selectRank (m:Maximal A r) (ρ:Six→ℕ):∃ q, Ranked A ρ q:= by
  classical
  let S:=univ.filter (fun t => Layout A t∧score A t=score A r)
  have mem (t:Six):t∈S↔Layout A t∧score A t=score A r:= by simp [S]
  obtain ⟨q,hq,best⟩:=exists_min_image S ρ ⟨r,(mem r).mpr ⟨m.1,rfl⟩⟩
  obtain ⟨l,e⟩:=(mem q).mp hq
  exact ⟨q,⟨l,fun t ht => (m.2 t ht).trans_eq e.symm⟩,
    fun t ht eq => best t ((mem t).mpr ⟨ht,eq.trans e⟩)⟩

theorem Ranked.saturated (m:Ranked A rank r) (l:Layout A t)
    {b:ℕ} (ub:rank t≤b) (lo:score A r≤ score A t):rank r≤b:=
  (m.2 t l (le_antisymm (m.1.2 t l) lo)).trans ub
end

open Base
section
/-- A realization of a group must send distinct slots to distinct vertices.
The neighborhood may be an overestimate. Equality excludes all other slots. -/
theorem hall {α:Type} (S:Finset α) (T:Finset V) (place:α→V)
    (inj:Function.Injective place) (dom:∀ i∈S, place i∈T):
    S.card≤T.card∧(S.card=T.card→∀ i∉S, place i∉T):= by
  have sub:S.image place⊆T:= by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact dom i hi
  have size:=card_image_of_injective S inj
  refine ⟨size ▸ card_le_card sub,fun eq i hi h => ?_⟩
  rw [←eq_of_subset_of_card_le sub (by omega)] at h
  obtain ⟨j,hj,e⟩:=mem_image.mp h
  exact hi (inj e ▸ hj)

/-- Two demands share a single limit on new hits. Their excess must be
met in the intersection before one pays any red capacities. -/
theorem pairCredit (U J K:Finset V) {a b top:ℤ}
    (j:a≤((U \ J).card:ℤ)) (k:b≤((U \ K).card:ℤ))
    (lim:(U.card:ℤ)≤top):
    a + b - top≤((U \ (J∪K)).card:ℤ):= by
  have sub:(U \ J)∪(U \ K)⊆U:=
    union_subset sdiff_subset sdiff_subset
  have meet:(U \ J)∩(U \ K)=U \ (J∪K):= by
    ext x; simp; tauto
  have:=card_le_card sub
  have t:=card_union_add_card_inter (U \ J) (U \ K)
  rw [meet] at t
  omega

variable {A:M} {u j k:V} (h:Avoid A)
include h

theorem residual (ne:u≠j) (blue:A u j=0)
    (R:Finset V) (known:R⊆redNeighbors A u):
    17 - deg A j - ((R \ redNeighbors A j).card:ℤ) ≤
      (((redNeighbors A u \ R) \ redNeighbors A j).card:ℤ):= by
  have e:redNeighbors A u \ redNeighbors A j =
      (R \ redNeighbors A j)∪((redNeighbors A u \ R) \ redNeighbors A j):= by
    ext x
    simp only [mem_sdiff,mem_union]
    have:= fun t:x∈R => known t
    tauto
  have bound:=card_union_le (R \ redNeighbors A j) ((redNeighbors A u \ R) \ redNeighbors A j)
  rw [←e,card_sdiff,inter_comm] at bound
  have:=card_redNeighbors h u
  have t:=card_redCommon h u j
  unfold redCommon at t
  have:=blueBound h ne blue
  omega

theorem pairOutside (R:Finset V) (known:R⊆redNeighbors A u)
    (nj:u≠j) (bj:A u j=0) (nk:u≠k) (bk:A u k=0)
    {hi:ℤ} (upper:deg A u≤hi):
    17 - deg A j - ((R \ redNeighbors A j).card:ℤ) +
      (17 - deg A k - ((R \ redNeighbors A k).card:ℤ)) - (hi - R.card) ≤
        (((redNeighbors A u \ R) \ (redNeighbors A j∪redNeighbors A k)).card:ℤ):= by
  refine pairCredit _ _ _ (residual h nj bj R known) (residual h nk bk R known) ?_
  rw [card_sdiff_of_subset known]
  have:=card_le_card known
  have:=card_redNeighbors h u
  omega
end

section
def readBit (x:ℕ) (i:V):ℤ:=(x.testBit i.val).toNat

/-- Columns in the order of the six-bit incidence key, with arbitrary slot labels. -/
def Column (A:M) (p:Equiv.Perm V) (a:V) (x:ℕ):=
  ∀ i, A a (p i)=readBit x i

def keyScore:Key→ℤ
  | (a,b,c,x,y,z) => (List.ofFn fun i:V =>
    if readBit a i + readBit b i + readBit c i=1 then
      readBit x i * readBit y i + readBit y i * readBit z i + readBit z i * readBit x i else 0).sum

theorem priorityBands:
    keys.length=36∧(List.range 36).all (fun i => keyScore (keyAt i) == band i):= by
  decide +kernel

def Matches (A:M):Six→Key→Prop
  | (a,b,c,x,y,z),(u,v,w,i,j,k) => ∃ p,
    Column A p a u∧Column A p b v∧Column A p c w ∧
    Column A p x i∧Column A p y j∧Column A p z k

variable {A:M} {t r:Six} {i j:ℕ}

theorem Matches.score_eq {k:Key} (m:Matches A t k):score A t=keyScore k:= by
  rcases t with ⟨a,b,c,x,y,z⟩
  rcases k with ⟨u,v,w,l,o,s⟩
  obtain ⟨p,ha,hb,hc,hx,hy,hz⟩:=m
  rw [score,←Equiv.sum_comp p,←List.sum_ofFn,keyScore]
  unfold Column at ha hb hc hx hy hz
  simp only [ha,hb,hc,hx,hy,hz]

def Known (A:M) (t:Six):=∃ i, i < 36∧Matches A t (keyAt i)

def orientations:Six→List Six
  | (a,b,c,x,y,z) => [(a,b,c,x,y,z),(b,c,a,y,z,x),(c,a,b,z,x,y),
    (b,a,c,y,x,z),(a,c,b,x,z,y),(c,b,a,z,y,x)]

theorem reorient (h:Avoid A) (m:Maximal A t) (e:r∈orientations t):
    Maximal A r:= by
  have rot {a b c x y z} (l:Maximal A (a,b,c,x,y,z)):Maximal A (b,c,a,y,z,x):= by
    obtain ⟨f,u,v,w⟩:=l.1
    refine ⟨⟨f.rotate h,v,w,u⟩,fun s hs => (l.2 s hs).trans_eq ?_⟩
    simp only [score,add_assoc,add_comm,add_left_comm]
  have flipL {a b c x y z} (l:Maximal A (a,b,c,x,y,z)):Maximal A (b,a,c,y,x,z):= by
    obtain ⟨f,u,v,w⟩:=l.1
    refine ⟨⟨f.reverse h,⟨v.1,v.2.2,v.2.1⟩,⟨u.1,u.2.2,u.2.1⟩,
      ⟨w.1,w.2.2,w.2.1⟩⟩,fun s hs => (l.2 s hs).trans_eq ?_⟩
    simp only [score,add_assoc,add_comm,add_left_comm,mul_comm]
  rcases t with ⟨a,b,c,x,y,z⟩
  simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact m
  · exact rot m
  · exact rot (rot m)
  · exact flipL m
  · exact rot (flipL m)
  exact rot (rot (flipL m))

noncomputable def priority (A:M) (t:Six):ℕ:= by
  classical
  exact if h:Known A t then Nat.find h else 36

theorem priority_le (hi:i < 36) (m:Matches A t (keyAt i)):priority A t≤ i:= by
  classical
  have k:Known A t:=⟨i,hi,m⟩
  rw [priority,dite_eq_left k]
  exact Nat.find_min' k ⟨hi,m⟩

theorem listed (e:priority A t < 36):Matches A t (keyAt (priority A t)):= by
  classical
  by_cases k:Known A t
  · rw [priority,dite_eq_left k]
    exact (Nat.find_spec k).2
  rw [priority,dite_eq_right k] at e
  omega

theorem scoreBand (hi:i < 36) (m:Matches A t (keyAt i)):score A t=band i:=
  m.score_eq.trans (beq_iff_eq.mp (List.all_eq_true.mp priorityBands.2 i (List.mem_range.mpr hi)))

/-- The selected root beats any represented layout, even if its three
corners were permuted to put that layout in the table. -/
theorem priorityBound (best:Ranked A (priority A) r) (hr:priority A r < 36)
    (l:Layout A t) (hi:i < 36) (m:Matches A t (keyAt i)):
    priority A r≤ i:= by
  by_contra! e
  have le:score A r≤ score A t:= by
    rw [scoreBand hi m,scoreBand hr (listed hr)]
    unfold band
    split_ifs <;> omega
  exact (not_le_of_gt e) (best.saturated l (priority_le hi m) le)
end
