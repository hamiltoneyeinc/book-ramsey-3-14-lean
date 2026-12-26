module
public import LeapsInBounds.Proofs.B314.WheelDecode

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile.Ring12
open Finset Base
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {A:M} {p u:V} {f:ℕ→V} {x:V→ℕ} (h:Avoid A) (w:Profile A p f 12 x)

def Census (B:Finset V) (x:V→ℕ) (r:List ℕ) :=
  ∀ g:ℕ→ℤ, total r g = ∑ z∈B,g (x z)

theorem table : (words 12).all (fun t =>
    hits 12 t != 5 ||
    ((indices.any (atPair t) || loose.contains t) &&
      (allowed high t == 0 || near.contains t) &&
      (indices.filter (atPair t)).length ≤ 1)) = true := by decide +kernel

include h w
/-- Separate one marked row per edge, the alternating row, five
available neighbours of that row, and the last unmarked row. -/
theorem partition (hu:u∈blueNeighbors A p) (e:x u=high) :
    ∃ ts∈products options indices, ∃ ys∈bags near 5 0, ∃ t∈loose,
      (∀ a∈ts,∃ v∈blueNeighbors A p,x v=a) ∧
      Census (blueNeighbors A p) x (ts ++ high::t::ys) := by
  let B:=blueNeighbors A p
  have six:hits 12 (x u)=6:=by rw [e]; decide +kernel
  obtain ⟨one,types⟩:=w.twelveProfile h
  have five (v:V) (hv:v∈B) (ne:v≠u) : hits 12 (x v)=5:=by
    rcases types v hv with s|s
    · have l:1<(B.filter fun z => hits 12 (x z)=6).card:=one_lt_card.mpr
        ⟨v,mem_filter.mpr ⟨hv,s⟩,u,mem_filter.mpr ⟨hu,six⟩,ne⟩
      unfold B at l
      omega
    exact s
  have line (v:V) (hv:v∈B) (ne:v≠u) :
      ((indices.any (atPair (x v))=true ∨ x v∈loose) ∧ (allowed high (x v)=0 ∨ x v∈near)) ∧
      (indices.filter (atPair (x v))).length ≤ 1 := by
    have q:=List.all_eq_true.mp table _ (w.realizes v hv).1
    simp only [bne_iff_ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
      decide_eq_true_eq] at q
    exact q.resolve_left (not_not.mpr (five v hv ne))
  choose g mem a b uniq using w.arc.tip h
  have mark (i:ℕ) : atPair (x (g i)) i=true:=by
    simp only [atPair,w.atDigit (mem i),a i,b i,beq_iff_eq]
    decide
  have diff (i:ℕ) : g i≠u:=by
    intro eq
    have t:=(w.types h hu).2.2.2 six i
    rw [←eq,a,b] at t
    omega
  let D:=(range 12).image g
  have sub:D⊆B:=by
    intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact mem i
  have inj:Set.InjOn g ↑(range 12):=by
    intro i hi j hj eq
    have ub:=(line _ (mem i) (diff i)).2
    have mj:=mark j
    rw [←eq] at mj
    have mi:i∈indices.filter (atPair (x (g i))):=
      List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hi),mark i⟩
    have m:j∈indices.filter (atPair (x (g i))):=
      List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),mj⟩
    by_contra ne
    have big:1<(indices.filter (atPair (x (g i)))).toFinset.card:=
      one_lt_card.mpr ⟨i,List.mem_toFinset.mpr mi,j,List.mem_toFinset.mpr m,ne⟩
    exact (not_le.mpr big) ((List.toFinset_card_le _).trans ub)
  have size:D.card=12:=by rw [show D=(range 12).image g from rfl,card_image_of_injOn inj,card_range]
  have ud:u∉D:=by
    intro m
    obtain ⟨i,_,v⟩:=mem_image.mp m
    exact diff i v
  let R:=B \ insert u D
  have sd:insert u D⊆B:=insert_subset hu sub
  have num:R.card=6:=by
    have:=w.rows
    rw [show R=B \ insert u D from rfl,card_sdiff_of_subset sd,card_insert_of_notMem ud,size]
    unfold B
    omega
  have free (v:V) (hv:v∈R): x v∈loose:=by
    obtain ⟨m,n⟩:=mem_sdiff.mp hv
    rw [mem_insert,not_or] at n
    rcases (line v m n.1).1.1 with k|k
    · obtain ⟨i,hi,t⟩:=List.any_eq_true.mp k
      simp only [atPair,beq_iff_eq,w.atDigit m] at t
      have:=h.binary (f i) v
      have:=h.binary (f (i+1)) v
      exact (n.2 (mem_image.mpr ⟨i,mem_range.mpr (List.mem_range.mp hi),
        (uniq i v m (by omega) (by omega)).symm⟩)).elim
    exact k
  let E:=R.filter fun v => x v∈near
  have av (v:V) (hv:v∈B): allowed high (x v) ≤ if x v∈near then (1:ℤ) else 0:=by
    by_cases q:x v∈near
    · rw [ite_eq_left q]; unfold allowed; split <;> decide
    rw [ite_eq_right q]
    by_cases ne:v=u
    · rw [ne,e]; decide +kernel
    exact le_of_eq (((line v hv ne).1.2).resolve_right q)
  have dis (v:V) (hv:v∈B) (q:x v∈near) : v∈R:=by
    refine mem_sdiff.mpr ⟨hv,?_⟩
    intro bad
    rcases mem_insert.mp bad with rfl|m
    · rw [e] at q
      exact (by decide +kernel : high∉near) q
    obtain ⟨i,hi,rfl⟩:=mem_image.mp m
    have check:near.all (fun t => !(indices.any (atPair t)))=true:=by decide +kernel
    have k:=List.all_eq_true.mp check _ q
    unfold indices at k
    rw [List.any_eq_true.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),mark i⟩] at k
    exact Bool.false_ne_true k
  have lower:5≤E.card:=by
    have r:=(w.rowCounts h u hu).1
    rw [e] at r
    have l:=r.trans (sum_le_sum av)
    have eq:B.filter (fun v => x v∈near)=E:=by
      ext v
      simp only [E,mem_filter]
      exact ⟨fun ⟨m,q⟩ => ⟨dis v m q,q⟩,fun ⟨m,q⟩ => ⟨(mem_sdiff.mp m).1,q⟩⟩
    rw [←sum_filter,eq,sum_const,nsmul_eq_mul,mul_one] at l
    omega
  obtain ⟨S,ss,sz⟩:=exists_subset_card_eq lower
  have sr:S⊆R:=ss.trans (filter_subset _ _)
  obtain ⟨v,vx⟩:=card_eq_one.mp (show (R \ S).card=1 by rw [card_sdiff_of_subset sr,num,sz])
  have vr:v∈R:=(mem_sdiff.mp (show v∈R \ S by rw [vx]; simp)).1
  let ys:=(S.val.map x).sort
  let ts:=indices.map fun i => x (g i)
  refine ⟨ts,mem_products ?_,ys,mem_bags ?_ ?_ (fun _ _ => Nat.zero_le _)
    (Multiset.pairwise_sort _ _),x v,free v vr,?_,?_⟩
  · intro i _
    exact List.mem_filter.mpr ⟨(w.realizes _ (mem i)).1,
      by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr (five _ (mem i) (diff i)),mark i⟩⟩
  · simp [ys,sz]
  · intro t ht
    unfold ys at ht
    rw [Multiset.mem_sort] at ht
    obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp ht
    exact (mem_filter.mp (ss hz)).2
  · intro t ht
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp ht
    exact ⟨_,mem i,rfl⟩
  intro F
  have ysum:(ys.map F).sum=∑ z∈S,F (x z):=by
    rw [←Multiset.sum_coe,←Multiset.map_coe]
    simp only [ys,Multiset.sort_eq,Multiset.map_map]
    rfl
  have tsum:(ts.map F).sum=∑ z∈D,F (x z):=by
    unfold ts indices D
    rw [sum_image inj,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  have rest:∑ z∈R,F (x z)=F (x v)+∑ z∈S,F (x z):=by
    rw [←sum_sdiff sr,vx,sum_singleton]
  change total _ _=∑ z∈B,F (x z)
  rw [←sum_sdiff sd,sum_insert ud,rest,e,total,List.map_append,List.sum_append,
    List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ysum,tsum]
  ring
