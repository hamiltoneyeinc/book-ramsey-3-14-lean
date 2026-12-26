module

public import LeapsInBounds.Proofs.B314.Prices

@[expose] public section

namespace LeapsInBounds.Proofs.B314
open Finset Base
open Flags
set_option maxHeartbeats 2500000

/-! The two-root part of the certificate. -/
def HighEdge (A:M):=∃ i j, A i j=1∧common A i j=2∧22≤deg A i + deg A j

variable {A:M}

theorem rev (h:Avoid A) {i j:V} {c:ℤ} (e:A i j=c):A j i=c:=
  (h.symm j i).trans e

theorem comm (h:Avoid A) (i j:V):common A i j=common A j i:= by
  rw [← card_redCommon h, ← card_redCommon h, redCommon, redCommon, Finset.inter_comm]

theorem blueBound (h:Avoid A) {i j:V} (ne:i≠j) (e:A i j=0):
    common A i j≤deg A i + deg A j - 17:= by
  have q:=blue_pair_red_common (A:=A) 2 13 i j ne e
  have:=deficit_nonnegative h i j
  norm_num at q
  omega

theorem small (no:¬HighEdge A) {i j:V} (e:A i j=1) (c:common A i j=2):
    deg A i + deg A j≤21:= by
  by_contra! h
  exact no ⟨i,j,e,c,by omega⟩

namespace Sample

def validPair (e a b c:ℤ):=decide (0≤c ∧
  ((e=0∧c≤a+b-17)∨(e=1∧c≤2∧(c=2→a+b≤21))))

def pairFee (f:Family) (e a b c:ℤ):=
  pay2 (f a) e (pairBins e a b c)

def pairCheck (f:Family) (e a b c:ℤ):=
  !validPair e a b c || decide (0≤pairFee f e a b c + pairFee f e b a c)

def pairChecks (f:Family):=
  loop (fun i => loop (fun j => loop (fun m => loop (fun k =>
    pairCheck f m (9+i) (9+j) k) 9) 2) 4) 4

def PairPass (f:Family):=
  ∀ e a b c:ℤ, 9≤a→a≤12→9≤b→b≤12→validPair e a b c=true →
    0≤pairFee f e a b c + pairFee f e b a c

theorem pairPass {f:Family} (ok:pairChecks f=true):PairPass f:= by
  intro e a b c l1 h1 l2 h2 hv
  have ht:=hv
  simp only [validPair,decide_eq_true_eq] at ht
  unfold pairChecks at ok
  have a1:=loop_get ok (show (a-9).toNat < 4 by omega)
  have a2:=loop_get a1 (show (b-9).toNat < 4 by omega)
  have a3:=loop_get a2 (show e.toNat < 2 by omega)
  have a4:=loop_get a3 (show c.toNat < 9 by omega)
  rw [show 9+((a-9).toNat:ℤ)=a by omega,show 9+((b-9).toNat:ℤ)=b by omega,
    show (e.toNat:ℤ)=e by omega,show (c.toNat:ℤ)=c by omega] at a4
  simpa [pairCheck,hv] using a4

variable {A:M} {f:Family} (h:Avoid A)
include h

theorem pairBill_nn (g:Range A) (no:¬HighEdge A) (pass:PairPass f)
    (e:ℤ) (be:e=0∨e=1):0≤allPair A f e:= by
  let price (a b:V):=pairFee f e (deg A a) (deg A b) (common A a b)
  have eq:allPair A f e=select A (pairMat e) fun p => price (p 1) (p 0):= by
    apply sel_eq
    intro p hp
    rw [pair_bins h hp]
    rfl
  rw [eq]
  apply sel_pair
  intro p hp
  dsimp only [price]
  rw [comm h (p 0) (p 1)]
  apply pass e _ _ _ (g.low _) (g.high _) (g.low _) (g.high _)
  have edge:A (p 1) (p 0)=e:=hp.2 1 0
  have ne:p 1≠p 0:=hp.1.ne (by decide)
  have nn:=bins_nn A p 3
  rw [pair_bins h hp] at nn
  change 0≤common A (p 1) (p 0) at nn
  unfold validPair
  apply decide_eq_true
  refine ⟨nn,?_⟩
  rcases be with be|be
  · exact Or.inl ⟨be,blueBound h ne (edge.trans be)⟩
  have red:=edge.trans be
  refine Or.inr ⟨be,h.red_cap _ _ red,?_⟩
  intro full
  exact small no red full

end Sample

/-! Arithmetic of three-root profiles. Each degree comes with the
codegree of the opposite edge. -/
namespace Sample

abbrev Tip:=ℤ×ℤ

def validFace (a b c:Tip) (k:ℤ):=decide (
  (a.2=2→b.1+c.1≤21)∧(b.2=2→a.1+c.1≤21)∧(c.2=2→a.1+b.1≤21) ∧
  ((k=1∧a.2=2∧b.2=2∧c.2=2)∨(k=0∧a.1+b.1+c.1≤32+a.2+b.2+c.2)))

def faceFee (f:Family) (k:ℤ) (a b c:Tip):=
  pay3 (f a.1) (triBins a.1 b.1 c.1 a.2 b.2 c.2 k)

def Good (f:Family) (a b c:Tip) (k:ℤ):=
  validFace a b c k=true→0≤sixWays (faceFee f k) a b c

def tip (i:ℕ):Tip:=(9+↑(i/2),1+↑(i%2))
def testFee (f:Family) (a b c:Tip) (k:ℤ):=
  !validFace a b c k || decide (0≤sixWays (faceFee f k) a b c)

def checkFace (f:Family) (i:ℕ):=
  loop (fun j => loop (fun l =>
    testFee f (tip l) (tip j) (tip i) 0 && testFee f (tip l) (tip j) (tip i) 1)
    (j+1)) (i+1)

def IsTip (x:Tip):=9≤x.1∧x.1≤12∧1≤x.2∧x.2≤2
def FacePass (f:Family):=∀ a b c, IsTip a→IsTip b→IsTip c→∀ k, Good f a b c k

variable {f:Family} {a b c:Tip} {k:ℤ}

theorem Good.left (q:Good f a b c k):Good f b a c k:= by
  intro v
  have r:=q (by unfold validFace at v ⊢; simp only [decide_eq_true_eq] at v ⊢; omega)
  unfold sixWays at *
  linarith only [r]

theorem Good.right (q:Good f a b c k):Good f a c b k:= by
  intro v
  have r:=q (by unfold validFace at v ⊢; simp only [decide_eq_true_eq] at v ⊢; omega)
  unfold sixWays at *
  linarith only [r]

theorem tip_eq (t:IsTip a):∃ i:ℕ, i < 8∧a=tip i:= by
  unfold IsTip at t
  refine ⟨(2*(a.1-9)+a.2-1).toNat,by omega,?_⟩
  ext <;> simp only [tip] <;> omega

theorem facePass (all:∀ i < 8, checkFace f i=true):FacePass f:= by
  intro a b c ta tb tc k
  obtain ⟨i,hi,rfl⟩:=tip_eq ta
  obtain ⟨j,hj,rfl⟩:=tip_eq tb
  obtain ⟨l,hl,rfl⟩:=tip_eq tc
  have sorted (x y z:ℕ) (xy:x≤y) (yz:y≤z) (hz:z < 8):
      Good f (tip x) (tip y) (tip z) k:= by
    intro v
    have ok:=all z hz
    unfold checkFace at ok
    have w:=loop_get (loop_get ok (Nat.lt_succ_of_le yz)) (Nat.lt_succ_of_le xy)
    have cases:k=0∨k=1:= by
      simp only [validFace,decide_eq_true_eq] at v
      omega
    rw [Bool.and_eq_true] at w
    rcases cases with rfl|rfl
    · simpa [testFee,v] using w.1
    simpa [testFee,v] using w.2
  rcases le_total i j with ij|ij
  · rcases le_total j l with jl|jl
    · exact sorted i j l ij jl hl
    rcases le_total i l with il|il
    · exact (sorted i l j il jl hj).right
    exact (sorted l i j il ij hj).left.right
  rcases le_total i l with il|il
  · exact (sorted j i l ij il hl).left
  rcases le_total j l with jl|jl
  · exact (sorted j l i jl il hi).right.left
  exact (sorted l j i jl ij hi).right.left.right

end Sample

/-! A common neighbor of three pairwise adjacent vertices completes a
4-clique. Otherwise each full side is a diamond with nonadjacent pages. -/
namespace Sample

variable {A:M} {a b c:V}

def meet (A:M) (a b c:V):ℤ:=
  if ∃ x, A a x=1∧A b x=1∧A c x=1 then 1 else 0

def spoke (A:M) (a b c:V):Tip:=(deg A a,common A b c)

variable (h:Avoid A)
include h

theorem mask7 (p:Fin 3→V) (x:V):
    mask A p x=7↔A (p 2) x=1∧A (p 1) x=1∧A (p 0) x=1:= by
  have q:=mask_spec h p x
  have l:=q.1
  have a:=q.2 0
  have b:=q.2 1
  have c:=q.2 2
  norm_num [cell] at a b c l
  rw [h.symm (p 2) x,h.symm (p 1) x,h.symm (p 0) x]
  omega

theorem bins_seven {p:Fin 3→V} (hp:Fits A triMat p):
    bins A p 7=meet A (p 2) (p 1) (p 0):= by
  unfold meet
  split
  next hit =>
    obtain ⟨x,hx⟩:=hit
    have sparex:x∈spare p:= by
      rw [spare_mem]
      rintro ⟨i,rfl⟩
      fin_cases i
      · exact red_ne h hx.2.2 rfl
      · exact red_ne h hx.2.1 rfl
      · exact red_ne h hx.1 rfl
    have lo:1≤bins A p 7:= by
      let q:= fun y => if mask A p y=7 then (1:ℤ) else 0
      have t:=single_le_sum (f:=q) (fun y _ => by unfold q; split <;> decide) sparex
      rw [show q x=1 from ite_eq_left ((mask7 h p x).mpr hx)] at t
      exact t
    have hi:=bins_nn A p 3
    have cap:=h.red_cap (p 1) (p 0) (hp.2 1 0)
    rw [tri_bins h hp] at hi
    simp only [triBins] at hi
    omega
  next miss =>
    unfold bins hist
    apply sum_eq_zero
    exact fun x _ => ite_eq_right (fun m => miss ⟨x,(mask7 h p x).mp m⟩)

theorem face_cap {p:Fin 3→V} (hp:Fits A triMat p) (no:¬HighEdge A):
    validFace (spoke A (p 2) (p 1) (p 0)) (spoke A (p 1) (p 2) (p 0))
      (spoke A (p 0) (p 2) (p 1)) (meet A (p 2) (p 1) (p 0))=true:= by
  have a:=hp.2 2 1
  have b:=hp.2 2 0
  have c:=hp.2 1 0
  change A (p 2) (p 1)=1 at a
  change A (p 2) (p 0)=1 at b
  change A (p 1) (p 0)=1 at c
  unfold validFace spoke
  apply decide_eq_true
  simp only
  refine ⟨small no c,small no b,small no a,?_⟩
  have v0:=bins_nn A p 0
  have v3:=bins_nn A p 3
  have v5:=bins_nn A p 5
  have v6:=bins_nn A p 6
  rw [tri_bins h hp] at v0 v3 v5 v6
  simp only [triBins] at v0 v3 v5 v6
  rw [←bins_seven h hp]
  have u:=h.red_cap _ _ a
  have v:=h.red_cap _ _ b
  have w:=h.red_cap _ _ c
  have pos:=bins_nn A p 7
  omega

theorem atTip (g:Range A) (ab:A a b=1) (ac:A a c=1) (bc:A b c=1):
    IsTip (spoke A a b c):= by
  refine ⟨g.low _,g.high _,?_,h.red_cap _ _ bc⟩
  have mem:a∈redCommon A b c:=mem_redCommon.mpr ⟨rev h ab,rev h ac⟩
  have nz:=card_pos.mpr (show (redCommon A b c).Nonempty from ⟨a,mem⟩)
  have co:=card_redCommon h b c
  simp only [spoke]
  omega

end Sample

/-! Apply the verified pair and triangle inequalities. -/
namespace Sample

variable {A:M} {f:Family} (h:Avoid A)
include h

theorem faceBill_nn (g:Range A) (no:¬HighEdge A) (pass:FacePass f):0≤allFace A f:= by
  let price (a b c:V):=faceFee f (meet A a b c) (spoke A a b c)
    (spoke A b a c) (spoke A c a b)
  have eq:allFace A f=select A triMat fun p => price (p 2) (p 1) (p 0):= by
    apply sel_eq
    intro p hp
    rw [tri_bins h hp,bins_seven h hp]
    rfl
  rw [eq]
  apply sel_face
  intro p hp
  have a:A (p 2) (p 1)=1:=hp.2 2 1
  have b:A (p 2) (p 0)=1:=hp.2 2 0
  have c:A (p 1) (p 0)=1:=hp.2 1 0
  have q:=pass _ _ _ (atTip h g a b c) (atTip h g (rev h a) c b)
    (atTip h g (rev h b) (rev h c) a) _ (face_cap h hp no)
  simpa only [sixWays,price,spoke,meet,and_assoc,and_left_comm,and_comm,comm h] using q

theorem bill_nn (g:Range A) (no:¬ HighEdge A) (p:PairPass f) (t:FacePass f):
    0≤bill A (mark A 9) (f 9) + bill A (mark A 10) (f 10) + bill A (mark A 11) (f 11) +
      bill A (mark A 12) (f 12):= by
  rw [byDegree_bill g]
  exact add_nonneg (add_nonneg (pairBill_nn h g no p 0 (.inl rfl))
    (pairBill_nn h g no p 1 (.inr rfl))) (faceBill_nn h g no t)

end Sample
