module
public import LeapsInBounds.Proofs.B314.WheelUnion
public import LeapsInBounds.Proofs.B314.WheelTwelve

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base
set_option maxHeartbeats 4800000

def digit (t i:ℕ):ℤ:=bit t (i%12)
def sides (t i:ℕ):=digit t (i+11)+digit t (i+1)

def fits (t y:ℕ):Bool:=(List.range 12).all fun i =>
  digit t i + digit t (i+1) != 2 ||
    (digit y (i+11) == digit y (i+2) && digit y (i+11)+digit y i+digit y (i+1) == 1)

def allowed (t y:ℕ):ℤ:=
  if fits t y && fits y t && decide ((∑ i∈range 12, digit t i*digit y i)≤2) then 1 else 0

/-- Only the exterior words enter these tests. An occurrence contributes
once for each vertex carrying it, including repeated words. -/
def RowCounts (B:Finset V) (x:V→ℕ):Prop:=
  ∀ u∈B, let t:=x u
    5≤∑ z∈B,allowed t (x z) ∧
    (hits 12 t=5 → ∀ i<12,
      1+2*digit t i+sides t i ≤ ∑ z∈B, if digit (x z) i=0 then allowed t (x z) else 0) ∧
    (∀ i<12, ∀ j<12, digit t i=1 → digit t j=1 →
      1+sides t i+sides t j ≤ ∑ z∈B,
        if digit (x z) i=0 ∧ digit (x z) j=0 then allowed t (x z) else 0)

variable {A:M} {p u v:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 12 x) (h:Avoid A)

include w in
theorem atDigit (hu:u∈blueNeighbors A p) (i:ℕ):digit (x u) i=A (f i) u:=
  ((w.realizes u hu).2 _ (Nat.mod_lt i (by decide))).trans (by rw [w.arc.modEq])

include w h
theorem fits_of_edge (hu:u∈blueNeighbors A p) (hv:v∈blueNeighbors A p) (e:A u v=1):
    fits (x u) (x v)=true:=by
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq,w.atDigit hu,w.atDigit hv]
  by_cases d:A (f i) u+A (f (i+1)) u=2
  · have:=h.binary (f i) u
    have:=h.binary (f (i+1)) u
    have a:A (f i) u=1:=by omega
    have b:A (f (i+1)) u=1:=by omega
    exact .inr (w.flanks h hu i a b hv (rev h e))
  exact .inl d

theorem rowCounts:RowCounts (blueNeighbors A p) x:=by
  intro u hu
  let B:=blueNeighbors A p
  have avail (z:V) (hz:z∈B):A u z≤allowed (x u) (x z):=by
    rcases h.binary u z with e|e
    · unfold allowed; rw [e]; split <;> decide
    have ub:(∑ i∈range 12, digit (x u) i*digit (x z) i)≤2:=by
      simp only [w.atDigit hu,w.atDigit hz]
      have low:0≤∑ y∈blueNeighbors A p,A u y*A z y:=by
        apply sum_nonneg
        intro y _
        rcases h.binary u y with a|a <;> rcases h.binary z y with b|b <;> simp [a,b]
      have:=w.arc.splitCommon h u z
      have:=h.red_cap _ _ e
      omega
    simp [e,allowed,w.fits_of_edge h hu hz e,w.fits_of_edge h hz hu (rev h e),ub]
  let c (i:ℕ):=∑ z∈B,A (f i) z*A u z
  have bound (i:ℕ):sides (x u) i + c i ≤ common A (f i) u:=by
    rw [sides,w.atDigit hu,w.atDigit hu]
    exact w.arc.sidesBound h u i
  obtain ⟨eq,lo⟩:=w.arc.load h hu
  refine ⟨lo.trans (sum_le_sum avail),?_,?_⟩
  · intro five i _
    have line (z:V) (hz:z∈B):A u z≤A (f i) z*A u z+
        (if digit (x z) i=0 then allowed (x u) (x z) else 0):=by
      rw [w.atDigit hz]
      rcases h.binary (f i) z with g|g <;> simp [g,avail z hz]
    have total:=sum_le_sum line
    rw [sum_add_distrib] at total
    have bj:=bound i
    unfold c B at *
    rw [w.atDigit hu]
    rcases h.binary (f i) u with a|a
    · have ne:f i≠u:=by
        intro t
        have m:=(w.arc.run i).1.py.1
        rw [t,(mem_blueNeighbors.mp hu).2] at m
        contradiction
      have b:=blueBound h ne a
      rw [(w.arc.run i).1.dy] at b
      rw [w.rim h hu,five] at eq
      norm_num at eq
      linarith! only [total,bj,b,eq,a]
    linarith! only [total,bj,lo,h.red_cap _ _ a,a]
  intro i _ j _ a b
  rw [w.atDigit hu] at a b
  have line (z:V) (hz:z∈B):A u z≤A (f i) z*A u z+A (f j) z*A u z+
      (if digit (x z) i=0 ∧ digit (x z) j=0 then allowed (x u) (x z) else 0):=by
    rw [w.atDigit hz,w.atDigit hz]
    rcases h.binary (f i) z with l|l <;> rcases h.binary (f j) z with k|k <;>
      simp [l,k,avail z hz]
    have:=h.binary u z
    omega
  have total:=sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib] at total
  have bi:=bound i
  have bj:=bound j
  unfold c B at *
  linarith! only [total,lo,bi,bj,h.red_cap _ _ a,h.red_cap _ _ b]
end LeapsInBounds.Proofs.B314.Triangle.Profile

namespace LeapsInBounds.Proofs.B314.Triangle.Profile.Ring12
open Finset Base
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def indices := List.range 12
def high := 1365
def loose := [597,661,677,681,1173,1189,1193,1194,1317,1321,1322,1353,
  1354,1362,2346,2378,2386,2388,2634,2642,2644,2706,2708,2724]
def near := [677,681,1193,1194,1322,2346,2378,2634,2642,2706,2708,2724]

def atPair (t i:ℕ) := digit t i + digit t (i+1) == 2

def options (i:ℕ) := (words 12).filter fun t => hits 12 t == 5 && atPair t i

def products (f:ℕ→List ℕ) : List ℕ→List (List ℕ)
  | [] => [[]]
  | i::is => (f i).flatMap fun t => (products f is).map (t::·)

theorem mem_products {f:ℕ→List ℕ} {v:ℕ→ℕ} {l:List ℕ} (h:∀ i∈l,v i∈f i) :
    l.map v ∈ products f l := by
  induction l with
  | nil => simp [products]
  | cons i l ih =>
    exact List.mem_flatMap.mpr ⟨_,h i List.mem_cons_self,
      List.mem_map.mpr ⟨_,ih (fun j m => h j (List.mem_cons_of_mem _ m)),rfl⟩⟩

/-- Pack the column totals in base 16. The tip at i has four fixed
hits and a choice between i+6 and i+7, taken cyclically. -/
def weight (t:ℕ) := (indices.map fun i => bit t i * 16^i).sum
def mass (r:List ℕ) := (r.map weight).sum
def unit := ((16:ℕ)^12-1)/15

def tipAt (i:ℕ) (e:Bool) :=
  ((options i).find? fun t => (t.testBit ((i+6)%12)) == e).getD 0

def readTips (q:ℕ) : List ℕ → List ℕ
  | [] => []
  | i::l => if q.testBit (4*((i+6)%12)) then tipAt i true :: readTips q l
    else tipAt i false :: readTips q l

/-- If q has digits 0 or 1 for the choices at positions i+6, the
other seven words have weight 3·unit + 15·q up to a single wrap. -/
def decode (a carry:ℕ) : List ℕ :=
  let q := (a + carry * (16^12-1) - 3*unit)/15
  if 3*unit ≤ a + carry * (16^12-1) && q &&& unit == q then readTips q indices
  else []

def recovers (ts:List ℕ) : Bool :=
  let a := 8*unit - mass ts
  ts == decode a 0 || ts == decode a 1

def bags (xs:List ℕ) : ℕ→ℕ→List (List ℕ)
  | 0,_ => [[]]
  | n+1,k => xs.flatMap fun t =>
    if k≤t then (bags xs n t).map (t::·) else []

theorem mem_bags {xs l:List ℕ} {k n:ℕ} (hn:l.length=n) (m:∀ t∈l,t∈xs)
    (lo:∀ t∈l,k≤t) (s:l.Pairwise (·≤·)) : l∈bags xs n k := by
  subst n
  induction l generalizing k with
  | nil => simp [bags]
  | cons t l ih =>
    obtain ⟨a,b⟩:=List.pairwise_cons.mp s
    rw [List.length_cons,bags,List.mem_flatMap]
    refine ⟨_,m t List.mem_cons_self,?_⟩
    rw [ite_eq_left (lo t List.mem_cons_self)]
    exact List.mem_map.mpr ⟨_,ih (fun z hz => m z (List.mem_cons_of_mem _ hz)) a b,rfl⟩

def both (i j y:ℕ) := digit y i * digit y j
def misses (t i j y:ℕ) :=
  if digit y i=0 ∧ digit y j=0 then allowed t y else (0:ℤ)

def total (r:List ℕ) (g:ℕ→ℤ) := (r.map g).sum

def pairTest (r:List ℕ) (i t:ℕ) :=
  let a := (if t.testBit ((i+6)%12) then i else i+1)%12
  let j := (a+6)%12
  !decide (digit t a=1 ∧ digit t j=1) ||
    decide (1+sides t a+sides t j ≤ total r (misses t a j))

def sideTest (r:List ℕ) (i t:ℕ) :=
  let k := (if t.testBit ((i+6)%12) then i+7 else i+6)%12
  hits 12 t != 5 ||
    decide (1+2*digit t k+sides t k ≤ total r (misses t k k))

def test (l ts:List ℕ) : Bool :=
  let r := ts ++ l
  let z := indices.zip ts
  !ts.isEmpty &&
    (z.all fun p => pairTest r p.1 p.2) &&
    (indices.all fun i => decide (total r (both i ((i+5)%12))≤4)) &&
    (z.all fun p => sideTest r p.1 p.2)

def reject (ys:List ℕ) : Bool :=
  let a := weight high + mass ys
  loose.all fun t =>
    let l := high::t::ys
    !(test l (decode (a+weight t) 0)) && !(test l (decode (a+weight t) 1))

def block (i n:ℕ) := (((bags near 5 0).drop i).take n).all reject
def tailOK (i:ℕ) := ((bags near 5 0).drop i).all reject

theorem join {i n:ℕ} (a:block i n=true) (b:tailOK (i+n)=true) : tailOK i=true:=by
  unfold tailOK at *
  rw [←List.take_append_drop n ((bags near 5 0).drop i),List.all_append,List.drop_drop,b]
  rw [Bool.and_eq_true]
  exact ⟨a,rfl⟩
