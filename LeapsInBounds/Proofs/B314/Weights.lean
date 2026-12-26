module
public import LeapsInBounds.Proofs.B314.Extension

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Sample
open Finset Flags
set_option maxHeartbeats 2500000

/- The four lists encode degree and page constraints, squares, mass
constraints and local squares. Their indices refer to the current chart. -/
abbrev Raw :=
  List (ℕ × List (ℕ×ℕ×ℕ) × List (ℕ×Bool×ℕ)) ×
  List (ℕ × List (ℕ×ℕ)) × List (ℕ×ℕ×Bool×ℕ) ×
  List (ℕ × List (ℕ×ℕ×ℕ×ℕ))

def rows : Reader Raw := do
  let d := 10 + (← field 1)
  let a ← fields (← field 7) do
    let i ← field 7
    let cs ← fields (← field 4) do return (← field 3, ← field 3, ← weightValue)
    let ds ← fields (← field 4) do return (← field 3, (← field 1)==1, ← weightValue)
    return (i,cs,ds)
  let b ← fields (← field 5) do return (← field 5, ← vectors d 16)
  let c ← fields (← field 5) do return (← field 5, ← field 9, (← field 1)==1, ← weightValue)
  let e ← fields (← field 3) do
    let i ← field 3
    let l ← fields (← field 7) do return (← field 2, ← field 2, ← weightValue, ← vectorCode d 8)
    return (i,l)
  return (a,b,c,e)

inductive Row where
  | basic (i:ℕ) (cs:List Cap) (ds:List TestD)
  | square (i:ℕ) (l:List (ℕ×ℕ))
  | bound (i n:ℕ) (up:Bool) (w:ℕ)
  | triple (i:ℕ) (l:List (Cap×ℕ))

structure Chart where
  x : List ℕ
  y : List ℕ
  z : List ℕ
  e : List (List ℕ)
  f : List (List ℕ)
  g : List (List ℕ)

def marked : Chart := ⟨R3,R4,R5,Re3,Re4,Re5⟩
def plain : Chart := ⟨U3,U4,U5,Ue3,Ue4,Ue5⟩

structure Valid (s:Chart) (S:Finset V) (w:List ℕ) : Prop where
  a : Stage S 3 s.x s.y s.e
  b : Stage S 4 s.y s.z s.f
  c : Stage S 5 s.z w s.g

theorem marked_ok {S:Finset V} : Valid marked S R6 := ⟨Rstage3,Rstage4,Rstage5⟩
theorem plain_ok : Valid plain univ U6 := ⟨Ustage3,Ustage4,Ustage5⟩

def Allows (A:M) (k:ℕ) := (k=1 → 376≤mass A) ∧ (k=2 → mass A≤374)

def charge (s:Chart) (b:Band) (k:ℕ) : Row → Packet
  | .basic i c d =>
    if i<s.z.length ∧ admissible 5 c=true ∧ d.all (fun a => decide (a.i<5))=true
    then basicPack 5 s.z s.g b i c d else blank
  | .square i l =>
    if i<s.y.length then squares 4 s.f s.g i l else blank
  | .bound i n u w =>
    if i<s.y.length ∧ (if u then k=2 ∧ n=374 else k=1 ∧ n=376)
    then mpack 4 s.y s.f s.g i n u w else blank
  | .triple i l =>
    if i<s.x.length ∧ admissible 3 (l.map Prod.fst)=true then
      triplePack 3 s.f s.g (s.e[i]?.getD []) (localSum 32 3 2 13 (get s.x i) l)
    else blank

variable {s:Chart} {A:M} {S:Finset V} {w:List ℕ} {b:Band} {k:ℕ}

theorem charge_ok (v:Valid s S w) (h:Avoid A) (d:Within A S b) (t:Allows A k)
    (r:Row) : Nonpos (F A S 6 w) (charge s b k r) := by
  cases r <;> simp only [charge] <;> split
  all_goals try exact Nonpos.blank
  · next e => exact basics_ok h d v.c e.1 _ _ e.2.1 e.2.2
  · next e => exact square_ok h v.b v.c e _
  · next u =>
      split
      · next e => exact mass_ok h v.b v.c e.1 _ _ _ (by simpa [u,e.2.2] using t.2 e.2.1)
      exact Nonpos.blank
  · next u =>
      split
      · next e => exact mass_ok h v.b v.c e.1 _ _ _ (by simpa [u,e.2.2] using t.1 e.2.1)
      exact Nonpos.blank
  · next e => exact local_term h v.a v.b v.c e.1 _ e.2

def groups (n:ℕ) (l:List Row) :=
  (List.range ((l.length+n-1)/n)).map fun i => (l.drop (i*n)).take n

def batches : Raw → List (List Row)
  | (a,b,c,d) =>
    groups 19 (a.map fun (i,x,y) => .basic i
      (x.map fun (j,l,t) => ⟨j,l,t⟩) (y.map fun (j,u,t) => ⟨j,u,t⟩)) ++
    groups 3 ((b.map fun (i,l) => .square i l) ++ (c.map fun (i,n,u,t) => .bound i n u t)) ++
    d.map fun (i,l) => [.triple i (l.map fun (j,m,t,q) => (⟨j,m,t⟩,q))]

def pieces (s:Chart) (b:Band) (k:ℕ) (a:Raw) :=
  (batches a).map fun l => Flags.join (l.map (charge s b k))

abbrev Values := List (ℤ × ℕ)
def matchesAt (ps:List Packet) (vs:Values) (i:ℕ) :=
  (ps[i]?.getD blank) = fromPair (vs[i]?.getD (0,0))
instance (ps:List Packet) (vs:Values) (i:ℕ) : Decidable (matchesAt ps vs i) := by
  unfold matchesAt
  infer_instance

def totalPack (n:ℕ) (vs:Values) :=
  Flags.join ((List.range n).map fun i => fromPair (vs[i]?.getD (0,0)))

theorem checked {a:Raw} {vs:Values} {n:ℕ} (v:Valid s S w) (h:Avoid A)
    (d:Within A S b) (t:Allows A k)
    (ok:∀ i, i<n → matchesAt (pieces s b k a) vs i) :
    Nonpos (F A S 6 w) (totalPack n vs) := by
  apply Nonpos.join
  intro p hp
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
  rw [←ok i (List.mem_range.mp hi)]
  cases e:(pieces s b k a)[i]? with
  | none => exact Nonpos.blank
  | some p =>
    obtain ⟨l,_,rfl⟩:=List.mem_map.mp (List.mem_of_getElem? e)
    apply Nonpos.join
    intro q hq
    obtain ⟨r,_,rfl⟩:=List.mem_map.mp hq
    exact charge_ok v h d t r
