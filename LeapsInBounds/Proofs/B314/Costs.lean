module

public import LeapsInBounds.Proofs.B314.Root

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Flags
set_option maxHeartbeats 2500000

/-! One-vertex extensions with page and degree budgets. -/
namespace Sample

/- Only the forms used for marked counts, adapted from BookRamseyMore
Blocks, Triples, PairMass, Quartets, Series and Extra. -/

section
variable {N t:ℕ} {r b:ℤ} {A:Mat N} {xs ys zs:List ℕ} {es fs:List (List ℕ)}

def used (t z i j:ℕ):=
  total (fun k => if k=i∨k=j then 0 else
    hit (atBit t z i j) (atBit t z i k) (atBit t z j k)) t

theorem used_eq (z:ℕ) (i j:Fin t):used t z i j=inside (matrix t z) i j:= by
  rw [used,total_range,←Fin.sum_univ_eq_sum_range]
  simp only [inside,matrix,Fin.val_inj]

structure Cap where
  i:ℕ
  j:ℕ
  a:ℕ

def coeff (N t:ℕ) (r b:ℤ) (z:ℕ) (e:Cap) (x:ℕ):=
  let c:=atBit t z e.i e.j
  (e.a:ℤ) * ((if c=1 then r else b) - used t z e.i e.j -
    ((N:ℤ)-t)*hit c (cell x e.i) (cell x e.j))

def pageCost (N t:ℕ) (r b:ℤ) (z x:ℕ):List Cap→ℤ
  | [] => 0
  | e::l => coeff N t r b z e x + pageCost N t r b z x l

def admissible (t:ℕ) (l:List Cap):=l.all fun e => decide (e.i < e.j∧e.j < t)

def weight (w x:ℕ):ℤ:=((w / 65536^x % 65536:ℕ):ℤ) - 32768

def score (N t i j:ℕ):List (ℕ×ℕ)→ℤ
  | [] => 0
  | (a,w)::l => (a:ℤ) * squareRow N t (weight w) i j + score N t i j l
end

section
def loc (D C:ℤ) (I w:ℕ→ℤ) (x y z:ℕ):=
  (C-I x-I y-(D-2)*I z) * (w x * w x + (D-1)*w x*w y)

theorem sum_loc {α:Type} [DecidableEq α] (U:Finset α) (m:α→ℕ)
    (C:ℤ) (I w:ℕ→ℤ):
    (∑ x∈U, ∑ y∈U.erase x, ∑ z∈(U.erase x).erase y,
      loc U.card C I w (m x) (m y) (m z)) =
      ((U.card:ℤ)-2)*(C-∑ z∈U, I (m z))*
      (((U.card:ℤ)-1)*(∑ x∈U, w (m x))^2):= by
  have pt x (hx:x∈U) y (hy:y∈U.erase x):
      (∑ z∈(U.erase x).erase y, loc U.card C I w (m x) (m y) (m z)) =
        ((U.card:ℤ)-2)*(C-∑ z∈U, I (m z))*
          (w (m x)*w (m x)+((U.card:ℤ)-1)*w (m x)*w (m y)):= by
    have size:(((U.erase x).erase y).card:ℤ)=(U.card:ℤ)-2:= by
      have a:=card_erase_add_one hx
      have b:=card_erase_add_one hy
      omega
    rw [show (∑ z∈(U.erase x).erase y, loc U.card C I w (m x) (m y) (m z)) =
        ∑ z∈(U.erase x).erase y,
          (C-I (m x)-I (m y)-((U.card:ℤ)-2)*I (m z)) *
          (w (m x)*w (m x)+((U.card:ℤ)-1)*w (m x)*w (m y)) from rfl]
    rw [←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,size,←mul_sum,
      sum_erase_eq_sub hy,sum_erase_eq_sub hx]
    ring
  rw [←sum_square U (fun x => w (m x)),mul_sum]
  exact sum_congr rfl fun x hx => by rw [mul_sum]; exact sum_congr rfl (pt x hx)
end

section
variable {α:Type} [DecidableEq α]

def pairMass (U:Finset α) (f:α→α→ℤ):=
  ∑ i∈U, ∑ j∈U.erase i, f i j

theorem removeOne (U:Finset α) (f:α→α→ℤ) (sym:∀ i j, f i j=f j i)
    {i:α} (hi:i∈U):
    pairMass U f=pairMass (U.erase i) f + 2*∑ j∈U.erase i, f i j:= by
  have step j (hj:j∈U.erase i):
      (∑ k∈U.erase j, f j k)=(∑ k∈(U.erase i).erase j, f j k) + f i j:= by
    have hij:i∈U.erase j:=mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    rw [erase_right_comm,sum_erase_eq_sub hij,sym i j]
    omega
  unfold pairMass
  rw [←add_sum_erase U (fun j => ∑ k∈U.erase j, f j k) hi, sum_congr rfl step,
    sum_add_distrib]
  ring

theorem removeTwo (U:Finset α) (f:α→α→ℤ) (sym:∀ i j, f i j=f j i)
    {i j:α} (hi:i∈U) (hj:j∈U.erase i):
    pairMass U f=pairMass ((U.erase i).erase j) f + 2*f i j +
      2*(∑ k∈(U.erase i).erase j, (f i k + f j k)):= by
  rw [removeOne U f sym hi,removeOne (U.erase i) f sym hj,sum_add_distrib,
    sum_erase_eq_sub (f:=f i) hj]
  ring

def pairCost (D a b c e:ℤ):=a*(2*a+2*(D-2)*(b+c)+(D-2)*(D-3)*e)

theorem completePair (U:Finset α) (f:α→α→ℤ) (sym:∀ i j, f i j=f j i)
    {i j:α} (hi:i∈U) (hj:j∈U.erase i):
    (∑ k∈(U.erase i).erase j, ∑ l∈((U.erase i).erase j).erase k,
      pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
      ((U.card:ℤ)-2)*(U.card-3:ℤ)*pairMass U f*f i j:= by
  let T:=(U.erase i).erase j
  let D:ℤ:=U.card
  have cardT:(T.card:ℤ)=D-2:= by
    have a:=card_erase_add_one hi
    have b:=card_erase_add_one hj
    unfold T D; omega
  have pt k (hk:k∈T):
      (∑ l∈T.erase k, pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        f i j*((D-3)*(2*f i j+2*(D-2)*(f i k+f j k)) +
          (D-2)*(D-3)*(∑ l∈T.erase k, f k l)):= by
    have hs:((T.erase k).card:ℤ)=D-3:= by
      have:=card_erase_add_one hk
      omega
    unfold pairCost
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hs,←mul_sum]
  rw [sum_congr rfl pt,removeTwo U f sym hi hj]
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,cardT]
  unfold pairMass
  unfold T D
  ring

theorem pair_square (U:Finset α) (f:α→α→ℤ) (sym:∀ i j, f i j=f j i):
    (∑ i∈U, ∑ j∈U.erase i, ∑ k∈(U.erase i).erase j,
        ∑ l∈((U.erase i).erase j).erase k, pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        ((U.card:ℤ)-2)*(U.card-3:ℤ)*(pairMass U f)^2:= by
  have inner i (hi:i∈U):
      (∑ j∈U.erase i, ∑ k∈(U.erase i).erase j, ∑ l∈((U.erase i).erase j).erase k,
        pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        ((U.card:ℤ)-2)*(U.card-3:ℤ)*pairMass U f*(∑ j∈U.erase i, f i j):= by
    rw [mul_sum]
    exact sum_congr rfl fun _ hj => completePair U f sym hi hj
  rw [sum_congr rfl inner,←mul_sum]
  change _ * pairMass U f * pairMass U f=_
  ring
end

section
variable {N t:ℕ} {A:Mat N} {r b:ℤ}

theorem mask_link (h:Avoiding r b A) (u:Fin t→Fin N) (x y:Fin N):
    (mask A (extend x u) y) % 2=(A x y).toNat:= by
  have a:=(mask_spec h (extend x u) y).2 0
  simp only [cell,Fin.val_zero,pow_zero,Nat.div_one,extend,Fin.cons_zero,h.symm y x] at a
  unfold extend
  omega

/-- A symmetric weight on a pair of vertices outside the root. -/
def linkIndex (t x y bit:ℕ):=min x y + 2^t * (max x y + 2^t * bit)

def links (A:Mat N) (u:Fin t→Fin N) (w:ℕ→ℤ) (x y:Fin N):=
  w (linkIndex t (mask A u x) (mask A u y) (A x y).toNat)

theorem links_symm (h:Avoiding r b A) (u:Fin t→Fin N) (w:ℕ→ℤ) (x y:Fin N):
    links A u w x y=links A u w y x:= by
  unfold links linkIndex
  rw [min_comm,max_comm,h.symm x y]

def quartet (N t:ℕ) (w:ℕ→ℤ) (x y z a:ℕ):ℤ:=
  pairCost ((N:ℤ)-t)
    (w (linkIndex t x (y/2) (y%2)))
    (w (linkIndex t x (z/2/2) (z/2%2)))
    (w (linkIndex t (y/2) (z/2/2) (z%2)))
    (w (linkIndex t (z/2/2) (a/2/2/2) (a%2)))
end

section
def lastPack (t:ℕ) (es:List (List ℕ)) (q:ℕ) (f:ℕ→ℤ):Packet:=
  if index q=0 then blank else
    combine (fun x => put (index (move es (index q-1) (shuffle t (permCode q) x))) (-f x)) (2^t)

def thirdLine (t:ℕ) (fs gs:List (List ℕ)) (ed:List ℕ)
    (f:ℕ→ℕ→ℕ→ℤ) (x:ℕ):Packet:=
  combine (fun y => lastPack (t+2) gs (advance (t+1) fs (get ed x) y)
     (fun z => f x (y/2) (z/2/2))) (2^(t+1))

def triplePack (t:ℕ) (fs gs:List (List ℕ)) (ed:List ℕ) (f:ℕ→ℕ→ℕ→ℤ):=
  combine (thirdLine t fs gs ed f) (2^t)

def fourthLine (t:ℕ) (fs gs hs:List (List ℕ)) (ed:List ℕ)
    (f:ℕ→ℕ→ℕ→ℕ→ℤ) (x y:ℕ):Packet:=
  let q:=advance (t+1) fs (get ed x) y
  combine (fun z => lastPack (t+3) hs (advance (t+2) gs q z) (f x y z)) (2^(t+2))

def fourthGroup (t:ℕ) (fs gs hs:List (List ℕ)) (ed:List ℕ)
    (f:ℕ→ℕ→ℕ→ℕ→ℤ) (x:ℕ):Packet:=
  combine (fourthLine t fs gs hs ed f x) (2^(t+1))

def fourPack (t:ℕ) (fs gs hs:List (List ℕ)) (ed:List ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℤ):=
  combine (fourthGroup t fs gs hs ed f) (2^t)
end

section
variable {N t:ℕ} {A:Mat N} {r b:ℤ}
def room (t:ℕ) (r b:ℤ) (z i j:ℕ):=
  (if atBit t z i j=1 then r else b) - used t z i j

def makes (t z i j x:ℕ):=
  hit (atBit t z i j) (cell x i) (cell x j)

theorem room_eq (r b:ℤ) (z:ℕ) (i j:Fin t):
    room t r b z i j=slack r b (matrix t z) i j:= by rw [room,used_eq]; rfl

def localCharge (N t:ℕ) (r b:ℤ) (z:ℕ) (a:Cap×ℕ) (x y u:ℕ):=
  let e:=a.1
  (e.a:ℤ) * loc ((N:ℤ)-t) (room t r b z e.i e.j) (makes t z e.i e.j) (weight a.2) x y u

def localSum (N t:ℕ) (r b:ℤ) (z:ℕ):List (Cap×ℕ)→ℕ→ℕ→ℕ→ℤ
  | [],_,_,_ => 0
  | a::l,x,y,u => localCharge N t r b z a x y u + localSum N t r b z l x y u

def pairTerms (N t:ℕ):List (ℕ×ℕ)→ℕ→ℕ→ℕ→ℕ→ℤ
  | [],_,_,_,_ => 0
  | (a,w)::l,x,y,z,u => (a:ℤ)*quartet N t (weight w) x y z u + pairTerms N t l x y z u
end

variable {t z i:ℕ} {A:M} {S:Finset V} {H:Mat t}
  {xs ys zs:List ℕ} {es fs:List (List ℕ)}

structure Band where
  lo:ℤ
  hi:ℤ
  first:ℤ
  last:ℤ

structure Within (A:M) (S:Finset V) (c:Band):Prop where
  all:∀ v, c.lo≤deg A v∧deg A v≤c.hi
  root:∀ v∈S, c.first≤deg A v∧deg A v≤c.last

structure TestD where
  i:ℕ
  upper:Bool
  a:ℕ

def debit (t z:ℕ) (c:Band) (e:TestD) (x:ℕ):ℤ:=
  let m:=total (fun k => atBit t z e.i k) t + ((32:ℤ)-t)*cell x e.i
  let low:= if e.i+1=t then c.first else c.lo
  let high:= if e.i+1=t then c.last else c.hi
  (e.a:ℤ) * (if e.upper then high - m else m - low)

def charges (t z:ℕ) (c:Band) (x:ℕ):List TestD→ℤ
  | [] => 0
  | e::l => debit t z c e x + charges t z c x l

theorem degreePartition (h:Avoid A) {u:Fin t→V} (hu:Fits A H u) (i:Fin t):
    ∑ k, H i k + ∑ x∈spare u, cell (mask A u x) i=deg A (u i):= by
  have old:∑ x∈univ.image u, A (u i) x=∑ k, H i k:= by
    rw [sum_image hu.1.injOn]
    exact sum_congr rfl fun j _ => hu.2 i j
  have new:∑ x∈spare u, A (u i) x=∑ x∈spare u, cell (mask A u x) i:= by
    exact sum_congr rfl fun x _ => (h.symm _ _).trans ((mask_spec h u x).2 i).symm
  rw [←old,←new,add_comm]
  exact sum_sdiff (subset_univ _)

variable {c:Band}

theorem debit_nn (h:Avoid A) (bounds:Within A S c) (pos:0 < t)
    (e:TestD) (ok:e.i < t):
    0≤∑ x∈range (2^t), debit t z c e x * cnt A S (ins (matrix t z) x):= by
  rw [one h S _ pos]
  apply pick_nn
  intro u hu marked
  let i:Fin t:=⟨e.i,ok⟩
  have card:=spare_card hu.1
  norm_num at card
  have ii:total (fun k => atBit t z e.i k) t=∑ k, matrix t z i k:= by
    rw [total_range,← Fin.sum_univ_eq_sum_range]
    rfl
  have part:=degreePartition h hu i
  rw [←ii] at part
  change total _ t + ∑ x∈spare u, cell (mask A u x) e.i=_ at part
  have rangeu:(if e.i+1=t then c.first else c.lo)≤deg A (u i) ∧
      deg A (u i)≤(if e.i+1=t then c.last else c.hi):= by
    by_cases eq:e.i+1=t
    · simp only [ite_eq_left eq]
      exact bounds.root _ (marked i eq)
    simp only [ite_eq_right eq]
    exact bounds.all _
  have nn:0≤(32:ℤ)-t:= by omega
  simp only [debit,← mul_sum]
  apply mul_nonneg (Int.natCast_nonneg _)
  cases e.upper <;> simp only [Bool.false_eq_true,ite_true,ite_false,sum_sub_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card]
  · rw [← part] at rangeu
    linarith only [mul_nonneg nn (sub_nonneg.mpr rangeu.1)]
  · rw [← part] at rangeu
    linarith only [mul_nonneg nn (sub_nonneg.mpr rangeu.2)]

theorem charge_nn (h:Avoid A) (bounds:Within A S c) (pos:0 < t)
    (l:List TestD) (ok:l.all (fun e => decide (e.i < t))=true):
    0≤∑ x∈range (2^t), charges t z c x l * cnt A S (ins (matrix t z) x):= by
  induction l with
  | nil => simp [charges]
  | cons e l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [charges,add_mul,sum_add_distrib]
    exact add_nonneg (debit_nn h bounds pos e (of_decide_eq_true ok.1)) (ih ok.2)

theorem page_nn (h:Avoid A) (S:Finset V) (H:Mat t) (pos:0 < t)
    {i j:Fin t} (ne:i≠j):
    0≤∑ x∈range (2^t), pageRow 32 2 13 H i j x * cnt A S (ins H x):= by
  rw [one h S _ pos]
  refine pick_nn fun u hu _ => ?_
  have rem:=remaining h hu ne
  have sz:=spare_card hu.1
  have w:=mul_le_mul_of_nonneg_left rem (show 0≤(↑(32:ℕ):ℤ) - t by omega)
  simp only [pageRow,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,sz]
  exact sub_nonneg.mpr w

theorem pageCost_mark (h:Avoid A) (S:Finset V) (pos:0 < t) {l:List Cap}
    (ok:admissible t l=true):
    0≤∑ x∈range (2^t), pageCost 32 t 2 13 z x l * cnt A S (ins (matrix t z) x):= by
  induction l with
  | nil => simp [pageCost]
  | cons e l ih =>
    have eh:=of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have et:admissible t l=true:=List.all_eq_true.mpr
      fun a ha => List.all_eq_true.mp ok a (by simp [ha])
    let i:Fin t:=⟨e.i,by omega⟩
    let j:Fin t:=⟨e.j,eh.2⟩
    have ne:i≠j:= fun eq => eh.1.ne (congrArg Fin.val eq)
    have row:=mul_nonneg (Int.natCast_nonneg e.a) (page_nn h S (matrix t z) pos ne)
    have eq (x:ℕ):coeff 32 t 2 13 z e x=(e.a:ℤ) * pageRow 32 2 13 (matrix t z) i j x:= by
      unfold pageRow slack
      rw [←used_eq]
      rfl
    simp only [pageCost,eq,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih et)

def onePack (t:ℕ) (ed:List ℕ) (f:ℕ→ℤ):=
  combine (fun x => put (index (get ed x)) (-f x)) (2^t)

theorem pack_one (h:Avoid A) (e:Stage S t xs ys es) (hi:i < xs.length)
    (f:ℕ→ℤ):
    Represents (F A S (t+1) ys) (onePack t (es[i]?.getD []) f)
      (∑ x∈range (2^t), -f x * cnt A S (ins (matrix t (get xs i)) x)):= by
  apply Represents.combine
  intro x hx
  rw [(e.first h hi hx).read]
  exact Represents.put _ (Nat.mod_lt _ (by decide:0 < 65536)) (by simp [F])

def basicPack (t:ℕ) (xs:List ℕ) (es:List (List ℕ)) (c:Band)
    (i:ℕ) (caps:List Cap) (tests:List TestD):=
  onePack t (es[i]?.getD []) fun x => pageCost 32 t 2 13 (get xs i) x caps + charges t (get xs i) c x tests

theorem basics_ok (h:Avoid A) (bounds:Within A S c) (e:Stage S t xs ys es)
    (hi:i < xs.length) (caps:List Cap) (tests:List TestD)
    (ok:admissible t caps=true) (okd:tests.all (fun a => decide (a.i < t))=true):
    Nonpos (F A S (t+1) ys) (basicPack t xs es c i caps tests):= by
  unfold basicPack
  refine ⟨_,?_,pack_one h e hi _⟩
  simp only [neg_mul,sum_neg_distrib,add_mul,sum_add_distrib]
  apply neg_nonpos.mpr
  exact add_nonneg (pageCost_mark h S e.pos ok) (charge_nn h bounds e.pos tests okd)

end Sample

/-! Two-vertex extensions and sums of squares on a restricted first vertex. -/
namespace Sample

variable {t z i q:ℕ} {A:M} {S:Finset V} {H:Mat t}
  {xs ys zs:List ℕ} {es fs:List (List ℕ)}

theorem pack_last (a:Ref A S H xs q) (h:Avoid A)
    (e:Stage S t xs ys es) (f:ℕ→ℤ):
    Represents (F A S (t+1) ys) (lastPack t es q f)
      (∑ x∈range (2^t), -f x * cnt A S (ins H x)):= by
  unfold lastPack
  by_cases no:index q=0
  · have hz x (hx:x∈range (2^t)):-f x * cnt A S (ins H x)=0:= by
      rw [a.last h e (mem_range.mp hx),ite_eq_left no]
      simp [F]
    rw [ite_eq_left no,sum_eq_zero hz]
    exact Represents.blank _
  rw [ite_eq_right no]
  apply Represents.combine
  intro x hx
  rw [a.last h e hx,ite_eq_right no]
  exact Represents.put _ (Nat.mod_lt _ (by decide:0 < 65536)) (by simp [F])

def twoPack (t:ℕ) (fs:List (List ℕ)) (ed:List ℕ) (f:ℕ→ℕ→ℤ):=
  combine (fun x => lastPack (t+1) fs (get ed x) (f x)) (2^t)

theorem pack_two (h:Avoid A) (e:Stage S t xs ys es) (v:Stage S (t+1) ys zs fs)
    (hi:i < xs.length) (f:ℕ→ℕ→ℤ):
    Represents (F A S (t+2) zs) (twoPack t fs (es[i]?.getD []) f)
      (∑ x∈range (2^t), ∑ y∈range (2^(t+1)),
        -f x y * cnt A S (ins (ins (matrix t (get xs i)) x) y)):= by
  apply Represents.combine
  intro x hx
  exact pack_last (e.first h hi hx) h v (f x)

theorem square_nn (h:Avoid A) (S:Finset V) (H:Mat t) (w:ℕ→ℤ) (pos:0 < t)
    (lt:t < 32):
    0≤(∑ i∈range (2^t), ∑ j∈range (2^(t+1)),
      squareRow 32 t w i (j/2) * cnt A S (ins (ins H i) j)):= by
  rw [two h S H pos]
  refine pick_nn fun u hu _ => ?_
  have sz:=spare_card hu.1
  have eq:=sum_square (spare u) (fun x => w (mask A u x))
  rw [sz] at eq
  unfold squareRow
  rw [eq]
  exact mul_nonneg (by omega) (sq_nonneg _)

theorem score_pos (h:Avoid A) (S:Finset V) (H:Mat t) (l:List (ℕ×ℕ))
    (pos:0 < t) (lt:t < 32):
    0≤(∑ x∈range (2^t), ∑ y∈range (2^(t+1)),
      score 32 t x (y/2) l * cnt A S (ins (ins H x) y)):= by
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    obtain ⟨a,w⟩:=a
    simp only [score,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (square_nn h S H _ pos lt)) ih

def squares (t:ℕ) (es fs:List (List ℕ)) (i:ℕ) (l:List (ℕ×ℕ)):=
  twoPack t fs (es[i]?.getD []) (fun x y => score 32 t x (y/2) l)

theorem square_ok (h:Avoid A) (e:Stage S t xs ys es) (v:Stage S (t+1) ys zs fs)
    (hi:i < xs.length) (l:List (ℕ×ℕ)):
    Nonpos (F A S (t+2) zs) (squares t es fs i l):= by
  unfold squares
  refine ⟨_,?_,pack_two h e v hi _⟩
  simp only [neg_mul,sum_neg_distrib]
  have:=e.small
  exact neg_nonpos.mpr (score_pos h S _ _ e.pos (by omega))

end Sample

/-! Estimate the entire degree sum on two extensions of a fixed prefix. -/
namespace Sample

variable {t z i:ℕ} {A:M} {S:Finset V} {H:Mat t}
  {xs ys zs:List ℕ} {es fs:List (List ℕ)}

theorem two_full (h:Avoid A) (S:Finset V) (H:Mat t) (pos:0 < t)
    (f:ℕ→ℕ→ℤ):
    (∑ i∈range (2^t), ∑ j∈range (2^(t+1)), f i j * cnt A S (ins (ins H i) j)) =
      pick A S H fun u => ∑ x∈spare u, ∑ y∈(spare u).erase x,
        f (mask A u x) (mask A (extend x u) y):= by
  have inner (i:ℕ):=one h S (ins H i) (by omega) (f i)
  simp only [inner]
  rw [pick_expand h S H pos (fun i v => ∑ y∈spare v, f i (mask A v y))]
  simp only [spare_cons]

def hits (t x:ℕ):=total (fun i => cell x i) t
def interior (t z:ℕ):=total (fun i => total (fun j => atBit t z i j) t) t

theorem mass_part (h:Avoid A) {u:Fin t→V} (hu:Fits A (matrix t z) u):
    mass A=interior t z + 2 * (∑ x∈spare u, hits t (mask A u x)) +
      ∑ x∈spare u, ∑ y∈(spare u).erase x, A x y:= by
  let old:=univ.image u
  let fresh:=spare u
  have split (f:V→ℤ):∑ x, f x=∑ x∈old, f x + ∑ x∈fresh, f x:= by
    rw [add_comm]
    exact (sum_sdiff (subset_univ _)).symm
  have inter:(∑ x∈old, ∑ y∈old, A x y)=interior t z:= by
    simp only [old,sum_image hu.1.injOn,hu.2,interior,total_range,
      ←Fin.sum_univ_eq_sum_range,matrix]
  have out (x:V):∑ y∈old, A x y=hits t (mask A u x):= by
    rw [hits,total_range,←Fin.sum_univ_eq_sum_range]
    unfold old
    rw [sum_image hu.1.injOn]
    exact sum_congr rfl fun i _ => ((mask_spec h u x).2 i).symm
  have back:(∑ x∈old, ∑ y∈fresh, A x y)=∑ y∈fresh, hits t (mask A u y):= by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [←out]
    exact sum_congr rfl fun x _ => h.symm _ _
  have rest:(∑ x∈fresh, ∑ y∈fresh, A x y) =
      ∑ x∈fresh, ∑ y∈fresh.erase x, A x y:= by
    refine sum_congr rfl fun x hx => ?_
    rw [sum_erase_eq_sub hx,h.loopless,sub_zero]
  unfold mass
  rw [split]
  have ds (x:V):deg A x=∑ y∈old, A x y + ∑ y∈fresh, A x y:=split _
  simp only [ds,sum_add_distrib]
  rw [inter,back,rest]
  simp only [out]
  unfold fresh
  ring

def estimate (t z x y:ℕ):ℤ:=
  interior t z + 2*((32:ℤ)-t)*hits t x + ((32:ℤ)-t)*((31:ℤ)-t)*cell y 0

theorem estimator (h:Avoid A) {u:Fin t→V} (hu:Fits A (matrix t z) u) (B:ℤ):
    (∑ x∈spare u, ∑ y∈(spare u).erase x,
        (estimate t z (mask A u x) (mask A (extend x u) y) - B)) =
      ((32:ℤ)-t)*((31:ℤ)-t)*(mass A - B):= by
  have sz:=spare_card hu.1
  norm_num at sz
  have pt (x:V) (hx:x∈spare u):
      (∑ y∈(spare u).erase x, (estimate t z (mask A u x) (mask A (extend x u) y) - B)) =
        ((31:ℤ)-t)*(interior t z + 2*(32-t)*hits t (mask A u x) - B) +
          ((32:ℤ)-t)*((31:ℤ)-t)*∑ y∈(spare u).erase x, A x y:= by
    have eq (y:V):cell (mask A (extend x u) y) 0=A x y:= by
      simpa [extend,h.symm y x] using (mask_spec h (extend x u) y).2 0
    have n:(((spare u).erase x).card:ℤ)=31 - t:= by
      have:=card_erase_add_one hx
      omega
    simp only [estimate,eq,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,n,←mul_sum]
    ring
  rw [sum_congr rfl pt,mass_part h hu]
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sz]
  ring

def mtest (t z:ℕ) (B:ℤ) (up:Bool) (w:ℕ) (x y:ℕ):=
  (w:ℤ) * (if up then -(estimate t z x y - B) else estimate t z x y - B)

theorem mtest_nn (h:Avoid A) (S:Finset V) (pos:0 < t) (lt:t < 32)
    (B:ℤ) (up:Bool) (w:ℕ) (bound:if up then mass A≤B else B≤mass A):
    0≤∑ x∈range (2^t), ∑ y∈range (2^(t+1)),
      mtest t z B up w x y * cnt A S (ins (ins (matrix t z) x) y):= by
  rw [two_full h S _ pos]
  apply pick_nn
  intro u hu _
  have scale:0≤((32:ℤ)-t)*((31:ℤ)-t):=mul_nonneg (by omega) (by omega)
  simp only [mtest,←mul_sum]
  apply mul_nonneg (Int.natCast_nonneg _)
  cases up
  · simp only [Bool.false_eq_true,ite_false,estimator h hu] at bound ⊢
    exact mul_nonneg scale (sub_nonneg.mpr bound)
  simp only [ite_true,sum_neg_distrib,estimator h hu] at bound ⊢
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos scale (sub_nonpos.mpr bound))

def mpack (t:ℕ) (xs:List ℕ) (es fs:List (List ℕ)) (i:ℕ)
    (B:ℤ) (up:Bool) (w:ℕ):Packet:=
  twoPack t fs (es[i]?.getD []) (mtest t (get xs i) B up w)

theorem mass_ok (h:Avoid A) (e:Stage S t xs ys es) (v:Stage S (t+1) ys zs fs)
    (hi:i < xs.length) (B:ℤ) (up:Bool) (w:ℕ)
    (bound:if up then mass A≤B else B≤mass A):
    Nonpos (F A S (t+2) zs) (mpack t xs es fs i B up w):= by
  unfold mpack
  refine ⟨_,?_,pack_two h e v hi _⟩
  simp only [neg_mul,sum_neg_distrib]
  have:=e.small
  exact neg_nonpos.mpr (mtest_nn h S e.pos (by omega) B up w bound)

end Sample

/-! Page slack times a square, now with an arbitrary permitted root set.
The combinatorial identity sum_loc and coefficient encodings are from
BookRamseyMore.Triples and Extra. -/
namespace Sample

variable {t z i:ℕ} {A:M} {S:Finset V} {H:Mat t}
  {xs ys zs ws:List ℕ} {es fs gs:List (List ℕ)}

theorem three (h:Avoid A) (S:Finset V) (H:Mat t) (pos:0 < t)
    (f:ℕ→ℕ→ℕ→ℤ):
    (∑ i∈range (2^t), ∑ j∈range (2^(t+1)), ∑ k∈range (2^(t+2)),
      f i (j/2) (k/2/2) * cnt A S (ins (ins (ins H i) j) k)) =
      pick A S H fun u => ∑ x∈spare u, ∑ y∈(spare u).erase x,
        ∑ z∈((spare u).erase x).erase y, f (mask A u x) (mask A u y) (mask A u z):= by
  have inner (i:ℕ):=two h S (ins H i) (by omega) (fun j k => f i (j/2) (k/2))
  simp only [inner]
  rw [pick_expand h S H pos (fun i v => ∑ y∈spare v, ∑ z∈(spare v).erase y,
    f i (mask A v y/2) (mask A v z/2))]
  simp only [spare_cons,mask_cons h]

theorem marked_loc (h:Avoid A) (S:Finset V) (H:Mat t) (w:ℕ→ℤ)
    {i j:Fin t} (ne:i≠j) (pos:0 < t) (lt:t+2≤32):
    0≤∑ x∈range (2^t), ∑ y∈range (2^(t+1)), ∑ z∈range (2^(t+2)),
      loc ((↑(32:ℕ):ℤ)-t) (slack 2 13 H i j)
        (fun u => hit (H i j) (cell u i) (cell u j)) w x (y/2) (z/2/2) *
        cnt A S (ins (ins (ins H x) y) z):= by
  rw [three h S H pos]
  apply pick_nn
  intro u hu _
  rw [←spare_card hu.1, sum_loc]
  have card:=spare_card hu.1
  exact mul_nonneg
    (mul_nonneg (by omega) (sub_nonneg.mpr (remaining h hu ne)))
    (mul_nonneg (by omega) (sq_nonneg _))

theorem markLocal_nn (h:Avoid A) (S:Finset V) (pos:0 < t)
    (lt:t+2≤32) {l:List (Cap×ℕ)} (ok:admissible t (l.map Prod.fst)=true):
    0≤∑ x∈range (2^t), ∑ y∈range (2^(t+1)), ∑ u∈range (2^(t+2)),
      localSum 32 t 2 13 z l x (y/2) (u/2/2) *
        cnt A S (ins (ins (ins (matrix t z) x) y) u):= by
  induction l with
  | nil => simp [localSum]
  | cons a l ih =>
    obtain ⟨e,w⟩:=a
    have he:=of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl:admissible t (l.map Prod.fst)=true:=List.all_eq_true.mpr
      fun u hu => List.all_eq_true.mp ok u (by simp [hu])
    let i:Fin t:=⟨e.i,by omega⟩
    let j:Fin t:=⟨e.j,he.2⟩
    have ne:i≠j:= fun eq => he.1.ne (congrArg Fin.val eq)
    have row:=mul_nonneg (Int.natCast_nonneg e.a) (marked_loc h S (matrix t z) (weight w) ne pos lt)
    rw [←room_eq] at row
    simp only [localSum,localCharge,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih hl)

theorem pack_three (h:Avoid A) (e:Stage S t xs ys es) (e':Stage S (t+1) ys zs fs)
    (e'':Stage S (t+2) zs ws gs) (hi:i < xs.length) (f:ℕ→ℕ→ℕ→ℤ):
    Represents (F A S (t+3) ws) (triplePack t fs gs (es[i]?.getD []) f)
      (∑ x∈range (2^t), ∑ y∈range (2^(t+1)), ∑ z∈range (2^(t+2)),
        -f x (y/2) (z/2/2) * cnt A S (ins (ins (ins (matrix t (get xs i)) x) y) z)):= by
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  exact pack_last ((e.first h hi hx).next h e' hy) h e'' (fun z => f x (y/2) (z/2/2))

theorem local_term (h:Avoid A) (e:Stage S t xs ys es) (e':Stage S (t+1) ys zs fs)
    (e'':Stage S (t+2) zs ws gs) (hi:i < xs.length) (l:List (Cap×ℕ))
    (ok:admissible t (l.map Prod.fst)=true):
    Nonpos (F A S (t+3) ws)
      (triplePack t fs gs (es[i]?.getD []) (localSum 32 t 2 13 (get xs i) l)):= by
  refine ⟨_,?_,pack_three h e e' e'' hi (localSum 32 t 2 13 (get xs i) l)⟩
  simp only [neg_mul,sum_neg_distrib]
  have:=e.small
  exact neg_nonpos.mpr (markLocal_nn h S e.pos (by omega) ok)

end Sample

/-! Paired squares for marked frequencies. Adapted from BookRamseyMore.Quartets,
Series and Extra, with the mark retained on the final prefix vertex. -/
namespace Sample

variable {t i:ℕ} {A:M} {S:Finset V} {H:Mat t}
  {xs ys zs ws vs:List ℕ} {es fs gs hs:List (List ℕ)}

noncomputable def four (A:M) (S:Finset V) (H:Mat t) (f:ℕ→ℕ→ℕ→ℕ→ℤ):=
  ∑ i∈range (2^t), ∑ j∈range (2^(t+1)), ∑ k∈range (2^(t+2)), ∑ l∈range (2^(t+3)),
    f i j k l * cnt A S (ins (ins (ins (ins H i) j) k) l)

theorem four_eq (h:Avoid A) (S:Finset V) (H:Mat t) (pos:0 < t)
    (f:ℕ→ℕ→ℕ→ℕ→ℤ):
    four A S H f =
      pick A S H fun u => ∑ x∈spare u, ∑ y∈(spare u).erase x,
        ∑ z∈((spare u).erase x).erase y, ∑ a∈(((spare u).erase x).erase y).erase z,
          f (mask A u x) (mask A (extend x u) y)
            (mask A (extend y (extend x u)) z)
            (mask A (extend z (extend y (extend x u))) a):= by
  let g' i j (v:Fin (t+2)→V):=∑ z∈spare v, ∑ a∈(spare v).erase z,
    f i j (mask A v z) (mask A (extend z v) a)
  let g'' i (v:Fin (t+1)→V):=∑ y∈spare v, g' i (mask A v y) (extend y v)
  have h2 i j:=two_full h S (ins (ins H i) j) (by omega) (f i j)
  have h3 i:(∑ j∈range (2^(t+1)), pick A S (ins (ins H i) j) (g' i j)) =
      pick A S (ins H i) (g'' i):=pick_expand h S _ (by omega) (g' i)
  simp only [four,h2]
  rw [show (fun i => ∑ j∈range (2^(t+1)), pick A S (ins (ins H i) j) (g' i j)) =
    (fun i => pick A S (ins H i) (g'' i)) from funext h3]
  rw [pick_expand h S H pos g'']
  simp only [g'',g',spare_cons]

theorem pair_nn (h:Avoid A) (S:Finset V) (H:Mat t) (w:ℕ→ℤ)
    (pos:0 < t) (le:t+3≤32):0≤four A S H (quartet 32 t w):= by
  rw [four_eq h S H pos]
  apply pick_nn
  intro u hu _
  have sz:=spare_card hu.1
  have a:=pair_square (spare u) (links A u w) (links_symm h u w)
  simp only [sz,links] at a
  simp only [quartet,mask_cons h,mask_link h]
  rw [a]
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) (sq_nonneg _)

theorem pair_nn_sum (h:Avoid A) (S:Finset V) (H:Mat t)
    (l:List (ℕ×ℕ)) (pos:0 < t) (lt:t+3≤32):
    0≤four A S H (pairTerms 32 t l):= by
  induction l with
  | nil => simp [four,pairTerms]
  | cons a l ih =>
    obtain ⟨a,w⟩:=a
    have z:=mul_nonneg (Int.natCast_nonneg a) (pair_nn h S H (weight w) pos lt)
    unfold four at *
    simp only [pairTerms,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg z ih

theorem pack_four (h:Avoid A) (e:Stage S t xs ys es) (e':Stage S (t+1) ys zs fs)
    (e'':Stage S (t+2) zs ws gs) (e''':Stage S (t+3) ws vs hs)
    (hi:i < xs.length) (f:ℕ→ℕ→ℕ→ℕ→ℤ):
    Represents (F A S (t+4) vs) (fourPack t fs gs hs (es[i]?.getD []) f)
      (-four A S (matrix t (get xs i)) f):= by
  simp only [four,←sum_neg_distrib,←neg_mul]
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  apply Represents.combine
  intro z hz
  exact pack_last (((e.first h hi hx).next h e' hy).next h e'' hz) h e''' (f x y z)

end Sample

end LeapsInBounds.Proofs.B314
