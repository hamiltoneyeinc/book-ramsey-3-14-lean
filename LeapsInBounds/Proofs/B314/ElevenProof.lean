module
public import LeapsInBounds.Proofs.B314.Eleven

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eleven
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

open Finset Base
variable {A:M} {p:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 11 x)

section
def eqv (t y:ℕ):ℤ:=if y=t then 1 else 0
def num (B:Finset V) (x:V→ℕ) (t:ℕ):=∑ z∈B,eqv t (x z)
def Matches (B:Finset V) (x:V→ℕ) (d:ℕ):=
  ∀ i<11,num B x (rot 307 i)=b d i

theorem signs (B:Finset V) (x:V→ℕ) (t:ℕ) : 0≤num B x t:=
  sum_nonneg fun _ _ => by unfold eqv; split <;> decide

theorem binary (k:ℕ) (g:ℕ→ℤ) (ok:∀ i<k,0≤g i ∧ g i≤1):
    ∃ d<2^k,∀ i<k,g i=b d i:=by
  induction k generalizing g with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨d,lt,e⟩:=ih (fun i => g (i+1)) (fun i hi => ok _ (by omega))
    have:=ok 0 (by omega)
    have sm:(g 0).toNat<2:=by omega
    refine ⟨2*d+(g 0).toNat,by rw [pow_succ]; omega,?_⟩
    intro i hi
    rw [b,Nat.testBit_two_pow_mul_add d (i:=1) sm]
    cases i with
    | zero =>
      rcases show g 0=0 ∨ g 0=1 by omega with q|q <;> rw [q] <;> rfl
    | succ i =>
      rw [ite_eq_right (by omega),Nat.succ_sub_one]
      exact e _ (by omega)

include w
theorem counts (i:ℕ) (hi:i<11):
    num (blueNeighbors A p) x (rot 339 i)+num (blueNeighbors A p) x (rot 307 i)+
    num (blueNeighbors A p) x (rot 307 ((i+7)%11))=1:=by
  have t:I.all (fun j => (words 11).all fun y =>
    eqv (rot 339 j) y+eqv (rot 307 j) y+eqv (rot 307 ((j+7)%11)) y ==
      (b y j:ℤ)*digit 11 y (j+1)):=by decide +kernel
  unfold num
  rw [←sum_add_distrib,←sum_add_distrib]
  exact (sum_congr rfl fun z hz => beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t _ (List.mem_range.mpr hi)) _ (w.realizes z hz).1)).trans
    (w.adjacent i hi)

theorem doubles (i:ℕ) (hi:i<11) :
    num (blueNeighbors A p) x (rot 307 i)=∑ z∈blueNeighbors A p,
      A (f i) z*A (f (i+1)) z*A (f (i+4)) z*A (f (i+5)) z:=by
  have t:I.all (fun j => (words 11).all fun y =>
    eqv (rot 307 j) y == (b y j:ℤ)*digit 11 y (j+1)*digit 11 y (j+4)*digit 11 y (j+5)):=by
    decide +kernel
  apply sum_congr rfl
  intro z hz
  rw [←val w hz hi,←dig w hz (i+1),←dig w hz (i+4),←dig w hz (i+5)]
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t _ (List.mem_range.mpr hi)) _ (w.realizes z hz).1)

theorem normalize (h:Avoid A):∃ g y d,Profile A p g 11 y ∧ d∈reps ∧
    Matches (blueNeighbors A p) y d:=by
  let B:=blueNeighbors A p
  have ok (i:ℕ) (hi:i<11):0≤num B x (rot 307 i) ∧ num B x (rot 307 i)≤1:=by
    refine ⟨signs _ _ _,?_⟩
    unfold B
    linarith only [counts w i hi,signs (blueNeighbors A p) x (rot 339 i),
      signs (blueNeighbors A p) x (rot 307 ((i+7)%11))]
  obtain ⟨d,lt,e⟩:=binary 11 (fun i => num B x (rot 307 i)) ok
  have t:(List.range 2048).all fun a =>
      (I.any fun i => a.testBit i && a.testBit ((i+7)%11)) ||
      reps.any fun q => I.any fun k => I.all fun i => b q i==b a ((k+i)%11):=by decide +kernel
  have c:=List.all_eq_true.mp t _ (List.mem_range.mpr lt)
  rw [Bool.or_eq_true] at c
  rcases c with fail|pass
  · obtain ⟨i,hi,j⟩:=List.any_eq_true.mp fail
    rw [Bool.and_eq_true] at j
    have a:=e i (List.mem_range.mp hi)
    have b':=e ((i+7)%11) (by omega)
    simp only [b,j.1,j.2,Bool.toNat_true,Nat.cast_one,B] at a b'
    linarith only [a,b',counts w i (List.mem_range.mp hi),signs (blueNeighbors A p) x (rot 339 i)]
  obtain ⟨q,hq,k⟩:=List.any_eq_true.mp pass
  obtain ⟨k,_,v⟩:=List.any_eq_true.mp k
  obtain ⟨y,u⟩:=(w.arc.shift k).toProfile h
  refine ⟨_,y,q,u,hq,?_⟩
  intro i hi
  rw [beq_iff_eq.mp (List.all_eq_true.mp v _ (List.mem_range.mpr hi)),←e _ (by omega),
    doubles u i hi,doubles w _ (by omega)]
  have shift (j:ℕ):f ((k+i)%11+j)=f (k+(i+j)):=by
    rw [←w.arc.modEq,Nat.mod_add_mod,w.arc.modEq,Nat.add_assoc]
  simp only [shift,w.arc.modEq]

end

section
open Profile.Ring12 (total mem_bags bags)
def L (i:ℕ):=rot 585 i
def Heavy (t:ℕ):=decide (hits 11 t=5)
def high (g:ℕ→ℤ) (y:ℕ):=if Heavy y then g y else 0

theorem distribute (ts:ℕ→List ℕ) (g:ℕ→ℤ) :
    total (I.flatMap ts) g=∑ i∈range 11,total (ts i) g:=by
  rw [←List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  unfold I
  generalize List.range 11=js
  unfold total
  induction js <;> simp [*]

theorem scale (g:ℕ→ℤ) (y t:ℕ):eqv t y*g y=eqv t y*g t:=by
  unfold eqv
  split <;> simp_all

theorem factor (B:Finset V) (x:V→ℕ) (g:ℕ→ℤ) (t:ℕ):
    (∑ z∈B,eqv t (x z)*g (x z))=num B x t*g t:=by
  rw [num,sum_mul]
  exact sum_congr rfl fun z _ => scale g _ _

include w
theorem heavyTotal {d:ℕ} (e:Matches (blueNeighbors A p) x d) (g:ℕ→ℤ) :
    ∑ z∈blueNeighbors A p,high g (x z) =
      total (tips d) g + ∑ z∈(blueNeighbors A p).filter (fun z => x z∈free),g (x z):=by
  let ab (i t:ℕ):=eqv (rot 339 i) t+eqv (rot 307 i) t
  have check:(words 11).all (fun t =>
    ((I.map fun i => ab i t).sum + (if t∈free then 1 else 0)) ==
      (if Heavy t then 1 else 0)):=by decide +kernel
  have line (z:V) (hz:z∈blueNeighbors A p) :
      high g (x z)=(∑ i∈range 11,ab i (x z)*g (x z)) +
        if x z∈free then g (x z) else 0:=by
    have t:=beq_iff_eq.mp (List.all_eq_true.mp check _ (w.realizes z hz).1)
    rw [←sum_mul,←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    have m:=congrArg (· * g (x z)) t
    simpa [add_mul,ite_mul,high,I] using m.symm
  rw [sum_congr rfl line,sum_add_distrib,←sum_filter,sum_comm,tips,distribute]
  congr 1
  apply sum_congr rfl
  intro i hi
  have a:=counts w i (mem_range.mp hi)
  have f:=signs (blueNeighbors A p) x (rot 339 i)
  rw [e _ (mem_range.mp hi),e _ (by omega)] at a
  simp only [ab,add_mul,sum_add_distrib]
  rw [factor,factor,e _ (mem_range.mp hi)]
  unfold b at *
  cases r:d.testBit i <;> cases s:d.testBit ((i+7)%11) <;>
    simp [r,s,total] at a ⊢ <;> first | omega |
      rw [show num (blueNeighbors A p) x (rot 339 i)=1 by omega]; simp

theorem lightTotal (g:ℕ→ℤ):
    ∑ z∈blueNeighbors A p,g (x z) = (∑ z∈blueNeighbors A p,high g (x z)) +
      ∑ i∈range 11,num (blueNeighbors A p) x (L i)*g (L i):=by
  have check:(words 11).all (fun t => (I.map fun i => eqv (L i) t).sum ==
    (if Heavy t then 0 else 1)):=by decide +kernel
  have line (z:V) (hz:z∈blueNeighbors A p):
      g (x z)=high g (x z)+(∑ i∈range 11,eqv (L i) (x z)*g (x z)):=by
    unfold I at check
    rw [←sum_mul,←List.toFinset_range,List.sum_toFinset _ List.nodup_range,
      beq_iff_eq.mp (List.all_eq_true.mp check _ (w.realizes z hz).1)]
    unfold high
    split <;> simp_all
  rw [sum_congr rfl line,sum_add_distrib,sum_comm (f:=fun z i => eqv (L i) (x z)*g (x z))]
  exact congrArg (_+·) (sum_congr rfl fun i _ => factor _ _ _ _)

def Census (A:M) (p:V) (x:V→ℕ) (q:List ℕ):=
  ∀ g:ℕ→ℤ,total q g=∑ z∈blueNeighbors A p,high g (x z)

theorem heavyList {d:ℕ} (e:Matches (blueNeighbors A p) x d):
    ∃ ys∈bags free (12-(tips d).length) 0,Census A p x (tips d++ys) ∧ (tips d++ys).length=12:=by
  let F:=(blueNeighbors A p).filter fun z => x z∈free
  let ys:=(F.val.map x).sort
  have c:Census A p x (tips d++ys):=by
    intro g
    rw [heavyTotal w e g,total,List.map_append,List.sum_append]
    congr 1
    rw [←Multiset.sum_coe,←Multiset.map_coe]
    simp only [ys,Multiset.sort_eq,Multiset.map_map]
    rfl
  have len:(tips d++ys).length=12:=by
    have t:=c fun _ => 1
    simp only [high,Heavy,decide_eq_true_eq,←sum_filter,sum_const,nsmul_eq_mul,
      mul_one,total,List.map_const',List.sum_replicate] at t
    have s:=w.quota
    change (((blueNeighbors A p).filter fun z => hits 11 (x z)=5).card:ℤ)-
      ((blueNeighbors A p).filter fun z => hits 11 (x z)=3).card=12 ∧
      (11<12→(((blueNeighbors A p).filter fun z => hits 11 (x z)=3).card:ℤ)=0) at s
    have:=s.2 (by decide)
    rw [this,sub_zero] at s
    exact Int.ofNat_injective (t.trans s.1)
  refine ⟨ys,mem_bags (by rw [List.length_append] at len; omega) ?_
    (fun _ _ => Nat.zero_le _) (Multiset.pairwise_sort _ _),c,len⟩
  intro y hy
  unfold ys at hy
  rw [Multiset.mem_sort] at hy
  obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp hy
  change z∈F at hz
  exact (mem_filter.mp hz).2

end

open Profile.Ring12 (total)

theorem realize {B:Finset V} {r:List ℕ} (size:(B.card:ℤ)=19)
    (c:∀ g:ℕ→ℤ,total r g=∑ z∈B,g (x z)):∃ l,Order B l ∧ l.map x=r:=by
  have retr (s:Multiset V) (q:List ℕ) (e:s.map x=q):
      ∃ l:List V,(l:Multiset V)=s ∧ l.map x=q:=by
    induction q generalizing s with
    | nil => exact ⟨[],(Multiset.map_eq_zero.mp e).symm,rfl⟩
    | cons y q ih =>
      obtain ⟨a,ma,rfl,eq⟩:=(Multiset.map_eq_cons x s q y).mpr e
      obtain ⟨l,rfl',el⟩:=ih _ eq
      exact ⟨a::l,by change a ::ₘ (l:Multiset V)=s; rw [rfl',Multiset.cons_erase ma],by simp [el]⟩
  have cnt (y:ℕ) (s:Multiset ℕ):(s.count y:ℤ)=(s.map (eqv y)).sum:=by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => by_cases e:a=y <;> simp [e,eqv,Multiset.count_cons,ih,add_comm]; exact Ne.symm e
  have eq:B.val.map x=r:=by
    apply Multiset.ext.mpr
    intro y
    rw [←Int.ofNat_inj]
    rw [cnt,cnt,Multiset.map_map,Multiset.map_coe,Multiset.sum_coe]
    exact (c (eqv y)).symm
  obtain ⟨l,e,t⟩:=retr _ r eq
  refine ⟨l,⟨e,?_⟩,t⟩
  have a:=congrArg Multiset.card e
  simp at a
  omega

include w
theorem recoverOk {q:List ℕ} (c:Census A p x q) (g:ℕ→ℤ):
    total (recover q) g=∑ z∈blueNeighbors A p,g (x z):=by
  unfold recover
  have app (a b:List ℕ):total (a++b) g=total a g+total b g:=by simp [total]
  rw [app,lightTotal w g,←c g]
  congr 1
  rw [distribute]
  apply sum_congr rfl
  intro i hi
  have check:I.all (fun j => (words 11).all fun y =>
    (triple j y:ℤ) == high (fun t => (triple j t:ℤ)) y + (if Heavy y then 0 else 1) +
      eqv (L j) y):=by decide +kernel
  have line (z:V) (hz:z∈blueNeighbors A p):=beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check _ (List.mem_range.mpr (mem_range.mp hi))) _ (w.realizes z hz).1)
  have s:=sum_congr rfl line
  have len:∑ z∈blueNeighbors A p,(if Heavy (x z) then (0:ℤ) else 1)=7:=by
    have e:=w.quota
    change (((blueNeighbors A p).filter fun z => hits 11 (x z)=5).card:ℤ)-
      ((blueNeighbors A p).filter fun z => hits 11 (x z)=3).card=12 ∧
      (11<12→(((blueNeighbors A p).filter fun z => hits 11 (x z)=3).card:ℤ)=0) at e
    rw [e.2 (by decide),sub_zero] at e
    simp only [Heavy,decide_eq_true_eq,←ite_not (hits 11 _=5),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have t:=card_filter_add_card_filter_not (s:=blueNeighbors A p) (fun z => hits 11 (x z)=5)
    have k:=congrArg (fun z:ℕ => (z:ℤ)) t
    rw [Nat.cast_add,w.rows,e.1] at k
    exact (show ∀ z:ℤ,12+z=19→z=7 by omega) _ k
  rw [sum_add_distrib,sum_add_distrib,len,←c] at s
  have valT:∑ z∈blueNeighbors A p,(triple i (x z):ℤ)=24:=by
    simp only [triple,Nat.cast_add,sum_add_distrib,digit,show b=bit from rfl]
    rw [w.columns i (mem_range.mp hi),w.columns _ (by omega),w.columns _ (by omega)]
    decide
  rw [valT,show total q (fun t => (triple i t:ℤ))=↑((q.map (triple i)).sum) by
    simp [total,List.map_map,Function.comp_def]] at s
  have nn:=signs (blueNeighbors A p) x (L i)
  unfold num at nn
  have a:(countAt q i:ℤ)=num (blueNeighbors A p) x (L i):=by unfold countAt num; omega
  simp only [total,List.map_replicate,List.sum_replicate,nsmul_eq_mul,a,L]

theorem bound {r:List ℕ} {k:ℕ} (e:k=4∨k=5)
    (c:∀ g:ℕ→ℤ,total r g=∑ z∈blueNeighbors A p,g (x z)):cap k r=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  have m:=List.mem_range.mp hi
  rw [decide_eq_true_eq,←Int.ofNat_le,Nat.cast_list_sum,List.map_map]
  exact (c _).trans_le (w.bound i m _ (Nat.mod_lt (i+k) (by decide)) (by omega))

theorem covered {d:ℕ} (e:Matches (blueNeighbors A p) x d):
    ∃ l,Order (blueNeighbors A p) l ∧ l.map x∈casesOf d:=by
  obtain ⟨ys,m,c,_⟩:=heavyList w e
  have ok:=recoverOk w c
  obtain ⟨l,o,f⟩:=realize w.rows ok
  refine ⟨l,o,List.mem_flatMap.mpr ⟨ys,m,?_⟩⟩
  have first:cap 4 (tips d++ys)=true:=by
    apply List.all_eq_true.mpr
    intro i hi
    have t:=of_decide_eq_true (List.all_eq_true.mp (bound w (.inl rfl) ok) i hi)
    simp only [recover,List.map_append,List.sum_append] at t
    apply decide_eq_true
    rw [List.map_append,List.sum_append]
    exact le_trans (Nat.le_add_right _ _) t
  have len:=(congrArg List.length f).symm
  rw [List.length_map,o.len] at len
  dsimp only
  rw [first,bound w (.inr rfl) ok,beq_iff_eq.mpr len]
  exact List.mem_singleton.mpr f
