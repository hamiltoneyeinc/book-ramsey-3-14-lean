module
public import LeapsInBounds.Proofs.B314.EightLimit
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 1200000

def force (t:ℕ) := t == 51 || t == 102
def ban (t:ℕ) := t == 73 || t == 148 || t == 204 || t == 153
def fit (q r:List ℕ) (u:ℕ) := q.all fun i => wt (u &&& col r i) ≤ 2

def partialRows (q:List ℕ) : List ℕ→List ℕ
  | [] => [0]
  | y::ys => (partialRows q ys).flatMap fun m =>
    let keep:=64*m+1
    let drop:=64*m
    if ban y then [drop] else
    if fit q (y::ys) keep then
      if force y then [keep] else [drop,keep]
    else if force y then [] else [drop]

def checks (t m d:ℕ) :=
  (List.range 8).all fun i => t.testBit i ||
    digit 8 t (i+7)+digit 8 t (i+1)+wt (m &&& col a8 i)+6 ≤ d

def reduced (q:List ℕ) (t:ℕ) :=
  (partialRows q a8).filter fun m => 5 ≤ wt m && wt m ≤ 8 && checks t m 12


theorem ensure {l:List V} {q:List ℕ} {x:V→ℕ} {g:V→Bool} (len:l.length≤19)
    (e:∀ z∈l,(force (x z) → g z) ∧ (ban (x z) → !g z))
    (ok:fit q (l.map x) (mask g l)):mask g l∈partialRows q (l.map x):=by
  induction l with
  | nil => simp [mask,partialRows]
  | cons y l ih =>
    have sz:l.length≤19:=by simp only [List.length_cons] at len;omega
    have prev:fit q (l.map x) (mask g l):=by
      refine List.all_eq_true.mpr fun i hi => ?_
      have hc:=List.all_eq_true.mp ok i hi
      simp only [col,mapped,meet,(small len _).1,(small sz _).1,decide_eq_true_eq] at hc ⊢
      rw [List.map_cons,List.sum_cons] at hc
      omega
    obtain ⟨c,d⟩:=e _ List.mem_cons_self
    rw [List.map_cons,partialRows]
    refine List.mem_flatMap.mpr ⟨_,ih sz (fun z hz => e z (List.mem_cons_of_mem _ hz)) prev,?_⟩
    cases t:g y
    · have a:force (x y)=false:=Bool.eq_false_iff.mpr (fun z => Bool.false_ne_true (t.symm.trans (c z)))
      simp only [mask,t,Bool.toNat_false,Nat.add_zero,a]
      split_ifs <;> simp_all
    have a:ban (x y)=false:=Bool.eq_false_iff.mpr (fun z => by simpa [t] using d z)
    simp only [List.map_cons,mask,t,Bool.toNat_true] at ok ⊢
    simp [a,ok]
    split <;> simp

variable {A:M} {p a u z v:V} {f:ℕ→V} {x:V→ℕ} {l s:List V}
  (h:Avoid A) (w:Profile A p f 8 x) (o:Order (blueNeighbors A p) l) (r:l.map x=a8)
  (os:SpareOrder A p f 8 s)

include h w o r
theorem checkCost (hz:z∈blueNeighbors A p) {d:ℕ} (big:deg A z≤d) :
    checks (x z) (adj A l z) d := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [Bool.or_eq_true,decide_eq_true_eq]
  have hi':=List.mem_range.mp hi
  have t:=near h w o hz i hi'
  rw [r] at t
  cases g:(x z).testBit i
  · have u:=t.2 (by rw [←val w hz hi',b,g];rfl)
    rw [show (8:ℕ)-1=7 from rfl] at u
    have:=(extra h w o hz).2
    exact .inr (by omega)
  exact .inl rfl

theorem included (hz:z∈blueNeighbors A p) {q:List ℕ}
    (line:∀ y∈l,(force (x y) → red A z y) ∧ (ban (x y) → !red A z y))
    (ok:q.all fun i => i<8 && (x z).testBit i)
    (low:14≤deg A z+2*(common A p z-3)):
    adj A l z∈reduced q (x z) := by
  apply List.mem_filter.mpr
  have cap:deg A z≤12:=(ranges h).high z
  constructor
  · rw [←r]
    refine ensure o.len.le line (List.all_eq_true.mpr ?_)
    intro i hi
    have m:=List.all_eq_true.mp ok _ hi
    rw [Bool.and_eq_true,decide_eq_true_eq] at m
    have c:=(near h w o hz i m.1).1 (by rw [←val w hz m.1,b,m.2];rfl)
    apply decide_eq_true
    change wt (adj A l z &&& col (l.map x) i) ≤ 2
    omega
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  have eq:=load h o z
  rw [(w.arc.load h hz).1] at eq
  have:= (w.arc.load h hz).2
  rw [(w.arc.load h hz).1] at this
  exact ⟨⟨by omega,by omega⟩,checkCost h w o r hz (by omega)⟩

def rimPay (t m i:ℕ) := digit 8 t (i+7)+digit 8 t (i+1)+wt (m &&& col a8 i)

def gate (t m i j du d c:ℕ) :=
  let v:=rimPay t m i
  decide (du+d ≤ 14+c+v+rimPay t m j) &&
  (d != 12 || (c != 2 && v != 2) || (du == 11 && c == 2 && v == 2))

omit o r in
theorem gateCap {i j:ℕ} (a:Full A (f i) u) (b:Full A (f j) u)
    (e:Full A (f i) (f j)) (d:10≤deg A u) (hz:z∈blueNeighbors A p)
    (uz:A u z=1) (iz:A (f i) z=1) (jz:A (f j) z=0):
    deg A u+deg A z ≤ 14+common A u z+common A (f i) z+common A (f j) z ∧
    (deg A z=12 → common A u z=2 ∨ common A (f i) z=2 →
      deg A u=11 ∧ common A u z=2 ∧ common A (f i) z=2) := by
  have ne:f j≠z:=fun h' => by
    have m:=(w.arc.run j).1.py.1
    rw [h',(mem_blueNeighbors.mp hz).2] at m
    contradiction
  have di:=(w.arc.run i).1.dy
  constructor
  · have t:=budget h a e.1 (rev h b.1) iz uz ne jz
    rw [comm h u (f j),b.2,e.2] at t
    have v:=blue_pair_red_common (A:=A) 2 13 (f j) z ne jz
    norm_num [(w.arc.run j).1.dy] at v
    have:=sum_nonneg (s:=univ) fun y _ => Basic.Edge.miss_nn A (f i) u (f j) z y
    omega
  intro dz c
  have k: u∈rim A z ∧ f i∈rim A z:=by
    rcases c with c|c
    · have r:=flip h (show Full A u z from ⟨uz,c⟩)
      have:=fullLimit h r
      have m:u∈rim A z:=memRim.mpr ⟨r,by
        by_contra q
        exact noTwelveTen h dz (by omega) r⟩
      exact ⟨m,(rimPage h dz m (rev h iz) (rev h a.1)).1⟩
    have m:f i∈rim A z:=memRim.mpr ⟨flip h ⟨iz,c⟩,di⟩
    exact ⟨(rimPage h dz m (rev h uz) a.1).1,m⟩
  exact ⟨(memRim.mp k.1).2,(flip h (memRim.mp k.1).1).2,(flip h (memRim.mp k.2).1).2⟩

theorem gateOK {i j du d c:ℕ} (a:Full A (f i) u) (b:Full A (f j) u)
    (e:Full A (f i) (f j)) (lo:10≤deg A u) (hz:z∈blueNeighbors A p)
    (uz:A u z=1) (iz:A (f i) z=1) (jz:A (f j) z=0)
    (hi:i<8) (hj:j<8) (du':(du:ℤ)=deg A u) (d':(d:ℤ)=deg A z) (c':(c:ℤ)=common A u z):
    gate (x z) (adj A l z) i j du d c := by
  have I:=rimCost h w o hz hi
  have J:=rimCost h w o hz hj
  rw [r,show (8:ℕ)-1=7 from rfl] at I J
  obtain ⟨cap,case'⟩:=gateCap h w a b e lo hz uz iz jz
  simp only [gate,rimPay,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    bne_iff_ne]
  refine ⟨?_,?_⟩
  · apply decide_eq_true
    omega
  by_cases q:deg A z=12
  · by_cases eq:common A u z=2 ∨ common A (f i) z=2
    · have:=case' q eq;omega
    omega
  omega
