module
public import LeapsInBounds.Proofs.B314.Search
public import LeapsInBounds.Proofs.B314.Packed

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
open Packed Finset Base
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

section
theorem weight (s:Finset V):wt (pack s)=s.card:=size_pack _
theorem minus (s t:Finset V):cut (pack s) (pack t)=pack (s \ t):=diff _ _
theorem packed_zero (s:Finset V):pack s=0↔s=∅:= by
  constructor
  · intro h
    have:=weight s
    rw [h] at this
    exact card_eq_zero.mp this.symm
  rintro rfl
  simp [pack]
theorem highest {s:Finset V} (ne:s.Nonempty):
    1 <<< (pack s).log2=64 ^ (s.max' ne).val ∧
    pack s - (1 <<< (pack s).log2)=pack (s.erase (s.max' ne)):= by
  let i:=s.max' ne
  have sm:pack (s.erase i) < 2 ^ (6*i.val):= by
    apply Nat.lt_pow_two_of_testBit
    intro j ge
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨k,hk,rfl⟩:=(bits _ _).mp e
    have lt:k < i:=lt_of_le_of_ne (le_max' s k (mem_erase.mp hk).2) (mem_erase.mp hk).1
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (show k.val < i.val from lt) (by decide:0 < 6))) ge
  have eq:pack s=2^(6*i.val) + pack (s.erase i):= by
    rw [pow_mul]
    exact (add_sum_erase _ (fun j:V => 64^j.val) (max'_mem s ne)).symm
  have pos:=Nat.two_pow_pos (6*i.val)
  have he:(pack s).log2=6*i.val:=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by omega,by rw [pow_succ]; omega⟩
  rw [he,Nat.shiftLeft_eq,one_mul,eq,Nat.add_sub_cancel_left,pow_mul]
  exact ⟨rfl,rfl⟩

theorem trimmed {s t:Finset V} (sub:t⊆s)
    (ord:∀ i∈s, ∀ j∈t, i < j→ i∈t):
    trim (s.card-t.card) (pack s)=pack t:= by
  induction s using induction_on_max with
  | empty => simp [subset_empty.mp sub,trim]
  | insert a s lt ih =>
    have ne:a∉s:= fun ha => (lt_irrefl a) (lt _ ha)
    by_cases h:a∈t
    · have eq:insert a s=t:=Subset.antisymm
        (insert_subset h (fun i hi => ord i (mem_insert_of_mem hi) a h (lt i hi))) sub
      rw [eq,Nat.sub_self,trim]
    have sub':t⊆s:= fun i hi => (mem_insert.mp (sub hi)).resolve_left
      (fun e => h (e ▸ hi))
    have m:=highest (insert_nonempty a s)
    have ma:(insert a s).max' (insert_nonempty a s)=a:= by
      apply le_antisymm _ (le_max' _ a (mem_insert_self _ _))
      apply max'_le
      intro i hi
      rcases mem_insert.mp hi with rfl|e
      · exact le_rfl
      exact (lt i e).le
    rw [ma,erase_insert ne] at m
    rw [card_insert_of_notMem ne,Nat.succ_sub (card_le_card sub'),trim,m.2]
    exact ih sub' (fun i hi => ord i (mem_insert_of_mem hi))

def Ordered (cs:List (Finset V)) (s t:Finset V):=
  ∀ i∈s, ∀ j∈t, i < j→(∀ c∈cs, i∈c↔j∈c)→ i∈t

theorem choices (cs:List (Finset V)) {s t:Finset V} (sub:t⊆s)
    (ord:Ordered cs s t):pack t∈choose (cs.map pack) (pack s) t.card:= by
  induction cs generalizing s t with
  | nil =>
    rw [List.map_nil,choose,weight,ite_eq_left (card_le_card sub)]
    exact List.mem_singleton.mpr (trimmed sub fun i hi j hj ij => ord i hi j hj ij (by simp)).symm
  | cons c cs ih =>
    rw [List.map_cons,choose,weight]
    split
    next h =>
      rw [card_eq_zero.mp (beq_iff_eq.mp h)]
      simp [pack]
    split
    next h =>
      rw [eq_of_subset_of_card_le sub (beq_iff_eq.mp h).ge]
      simp
    rw [ite_eq_right (not_lt.mpr (card_le_card sub)),minus,meet]
    dsimp only
    split
    next h =>
      simp only [Bool.or_eq_true,beq_iff_eq,packed_zero] at h
      apply ih sub
      intro i hi j hj ij same
      apply ord i hi j hj ij
      intro a ha
      rcases List.mem_cons.mp ha with rfl|e
      · rcases h with l|r
        · exact iff_of_true (sdiff_eq_empty_iff_subset.mp l hi)
            (sdiff_eq_empty_iff_subset.mp l (sub hj))
        exact iff_of_false (fun h => by have:=mem_inter.mpr ⟨hi,h⟩; rw [r] at this; contradiction)
          (fun h => by have:=mem_inter.mpr ⟨sub hj,h⟩; rw [r] at this; contradiction)
      exact same a e
    have a:t \ c⊆s \ c:=sdiff_subset_sdiff sub (Subset.refl _)
    have b:t∩c⊆s∩c:=inter_subset_inter sub (Subset.refl _)
    have p:=ih a (by
      intro i hi j hj ij same
      obtain ⟨u,v⟩:=mem_sdiff.mp hi
      obtain ⟨w,z⟩:=mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨ord i u j w ij (by simpa [v,z] using same),v⟩)
    have q:=ih b (by
      intro i hi j hj ij same
      obtain ⟨u,v⟩:=mem_inter.mp hi
      obtain ⟨w,z⟩:=mem_inter.mp hj
      exact mem_inter.mpr ⟨ord i u j w ij (by simpa [v,z] using same),v⟩)
    have e:(t \ c).card + (t∩c).card=t.card:= by
      have di:Disjoint (t \ c) (t∩c):=disjoint_left.mpr fun _ m n =>
        (mem_sdiff.mp m).2 (mem_inter.mp n).2
      rw [←card_union_of_disjoint di,sdiff_union_inter]
    rw [List.mem_flatMap,weight]
    refine ⟨(t \ c).card,List.mem_range.mpr (Nat.lt_succ_of_le
      (le_min (by omega) (card_le_card a))),List.mem_flatMap.mpr ⟨_,p,?_⟩⟩
    rw [show t.card - (t \ c).card=(t∩c).card by omega]
    exact List.mem_map.mpr ⟨_,q,by rw [Packed.union,sdiff_union_inter]⟩
end

section
abbrev Label:=Equiv.Perm V
def slots (p:Label) (s:Finset V):=s.map p.symm.toEmbedding
def bits (p:Label) (s:Finset V):=pack (slots p s)
def entry (A:M) (p:Label) (x:V):Col:=(bits p {x},bits p (redNeighbors A x))
def board (A:M) (p:Label) (l:List V):=l.map (entry A p)

variable {A:M} {p:Label} {x y:V} {l:List V}
theorem atSlot {i:V} {s:Finset V}:i∈slots p s↔p i∈s:=mem_map_equiv
theorem bitsMeet (s t:Finset V):bits p s &&& bits p t=bits p (s∩t):= by
  rw [bits,bits,bits,meet,slots,slots,slots,map_inter]
theorem bitsUnion (s t:Finset V):bits p s ||| bits p t=bits p (s∪t):= by
  rw [bits,bits,bits,Packed.union,slots,slots,slots,map_union]
theorem bitsCut (s t:Finset V):cut (bits p s) (bits p t)=bits p (s \ t):= by
  rw [bits,bits,bits,minus,slots,slots,slots,Finset.map_sdiff]
theorem bitsWt (s:Finset V):wt (bits p s)=s.card:= by rw [bits,weight,slots,card_map]
theorem bitsZero (s:Finset V):bits p s=0↔s=∅:= by rw [bits,packed_zero,slots,map_eq_empty]
theorem everything (p:Label):allBits=bits p univ:= by
  rw [bits,slots,map_univ_equiv,pack,←List.sum_ofFn]
  decide +kernel
theorem test {s:Finset V}:bits p s &&& bits p {x}=0↔x∉s:= by
  rw [bitsMeet,bitsZero,eq_empty_iff_forall_notMem]
  simp
theorem fixed_eq:fixed (board A p l)=bits p l.toFinset:= by
  induction l with
  | nil => simp [fixed,board,bits,slots,pack]
  | cons a l ih =>
    change (bits p {a} ||| fixed (board A p l))=_
    rw [ih,bitsUnion,List.toFinset_cons,singleton_union]
theorem known_eq (h:Avoid A):known (board A p l) (bits p {x}) =
    bits p (l.toFinset∩redNeighbors A x):= by
  induction l with
  | nil => simp [known,board,bits,slots,pack]
  | cons a l ih =>
    change (if bits p (redNeighbors A a) &&& bits p {x} == 0 then known (board A p l) _
      else bits p {a} ||| known (board A p l) _)=_
    simp only [ih,beq_iff_eq,test,mem_redNeighbors,h.symm a x,List.toFinset_cons,bitsUnion]
    split <;> rename_i e <;> congr 1 <;> ext i <;>
      by_cases eq:i=a <;> simp [eq,mem_redNeighbors,e]
    tauto

def Prefix (A:M) (p:Label) (l:List V) (x:V):=
  ∀ i j:V, p i∉insert x l.toFinset→ p j∉insert x l.toFinset→ i < j →
    (∀ a∈l, A a (p i)=A a (p j))→A x (p j)=1→A x (p i)=1

theorem relabel (A:M) (p:Label) (l:List V) (x:V):
    ∃ q, board A p l=board A q l∧bits p {x}=bits q {x}∧Prefix A q l x:= by
  let D:=slots p l.toFinset
  let v:=p.symm x
  obtain ⟨q,hv,hk,ord⟩:=Packed.relabel A p D v
  have eq:q v=x:=hv.trans (p.apply_symm_apply x)
  have old (a:V) (ha:a∈l):
      q (p.symm a)=a∧∀ i, A a (q i)=A a (p i):= by
    have e:p.symm a∈D:=atSlot.mpr (by simpa using ha)
    simpa only [(hk _ e).1,Equiv.apply_symm_apply] using hk _ e
  have sg (a:V) (e:q (p.symm a)=a):bits p {a}=bits q {a}:= by
    simp only [bits,slots,map_singleton,Equiv.toEmbedding_apply,q.eq_symm_apply.mpr e]
  refine ⟨q,List.map_congr_left (fun a ha => ?_),sg x eq,?_⟩
  · apply Prod.ext (sg a (old a ha).1)
    change pack (slots p (redNeighbors A a))=pack (slots q (redNeighbors A a))
    congr 1
    ext i
    rw [atSlot,atSlot,mem_redNeighbors,mem_redNeighbors,(old a ha).2]
  intro i j ni nj ij same
  have free {i:V} (u:q i∉insert x l.toFinset):i∉insert v D:= by
    intro m
    apply u
    rcases mem_insert.mp m with rfl|e
    · exact mem_insert.mpr (.inl eq)
    rw [(hk i e).1]
    exact mem_insert_of_mem (atSlot.mp e)
  have a:=ord i j (free ni) (free nj) ij (by
    intro k e
    have t:=same (p k) (List.mem_toFinset.mp (atSlot.mp e))
    rwa [←(hk _ e).2,←(hk _ e).2,(hk _ e).1])
  rwa [eq] at a

theorem contains (h:Avoid A) (u:Prefix A p l x) (g f:Finset V)
    (lo:redNeighbors A x \ l.toFinset⊆f) (hi:∀ i∈f, i∉insert x l.toFinset):
    bits p (g∩(redNeighbors A x \ l.toFinset)) ∈
      quota (board A p l) (bits p f) (known (board A p l) (bits p {x}))
        (bits p g) (g∩redNeighbors A x).card:= by
  let t:=g∩(redNeighbors A x \ l.toFinset)
  have sub:slots p t⊆slots p (g∩f):= by
    intro i e
    exact atSlot.mpr (inter_subset_inter (Subset.refl g) lo (atSlot.mp e))
  have ord:Ordered (l.map fun a => slots p (redNeighbors A a)) (slots p (g∩f)) (slots p t):= by
    intro i ei j ej ij same
    obtain ⟨gi,fi⟩:=mem_inter.mp (atSlot.mp ei)
    obtain ⟨_,rj,nj⟩:=(show p j∈g∧p j∈redNeighbors A x∧p j∉l.toFinset from
      by simpa [t,mem_inter,mem_sdiff] using atSlot.mp ej)
    have a (k:V) (hk:k∈l):A k (p i)=A k (p j):= by
      have e:=same _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      rw [atSlot,atSlot,mem_redNeighbors,mem_redNeighbors] at e
      have:=h.binary k (p i)
      have:=h.binary k (p j)
      omega
    exact atSlot.mpr (mem_inter.mpr ⟨gi,mem_sdiff.mpr ⟨mem_redNeighbors.mpr
      (u i j (hi _ fi) (hi _ (lo (mem_sdiff.mpr ⟨rj,nj⟩))) ij a (mem_redNeighbors.mp rj)),
      fun q => hi _ fi (mem_insert_of_mem q)⟩⟩)
  have m:=choices _ sub ord
  have e:(g∩(l.toFinset∩redNeighbors A x)).card + t.card=(g∩redNeighbors A x).card:= by
    rw [inter_comm l.toFinset,←inter_assoc]
    simpa only [inter_sdiff_assoc,t] using card_inter_add_card_sdiff (g∩redNeighbors A x) l.toFinset
  rw [quota,known_eq h,bitsMeet,bitsWt,bitsMeet]
  rw [ite_eq_left (by omega),show (g∩redNeighbors A x).card -
    (g∩(l.toFinset∩redNeighbors A x)).card=t.card by omega]
  rw [show (slots p t).card=t.card from card_map _] at m
  simpa only [bits,board,entry,List.map_map,Function.comp_def,t] using m
end
