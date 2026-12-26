module
public import LeapsInBounds.Proofs.B314.Sparse

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search.Tight
open Triangle Triangle.Star

/-- The three offsets select the corners. Check their degrees and all three edges. -/
def face (s : Board) (z : Nat) : Option Page := do
  let a ← s[z%32]?
  let b ← s[z/32%32]?
  let c ← s[z/1024%32]?
  if wt a.2 == 11 && full a b && full a c && b.1 < c.1 && full b c then
    some (a,b,c)
  else none

def slot (i : Nat) := i.log2/6
def mark (n : Nat) (s : Board) (g : Eight.Board) (p : Page) : Option Eight.Board :=
  let (a,b,c) := p
  let i := other a b c
  let j := other b c a
  let k := other c a b
  let x := g.R (slot i)
  let y := g.R (slot j)
  let z := g.R (slot k)
  let u := singles a.2 b.2 c.2
  let drop := j ||| k ||| ban n u x y z
  let t := cut (cut allBits (g.B (slot i))) drop
  let strict := taxed s a.2 b.2 c.2 j || taxed s a.2 b.2 c.2 k
  if common3 u x y z ≤ n && x &&& drop == 0 && testSlots t a.2 b.2 c.2 strict then
    some (Eight.stamp g (slot i) (pins t a.2 b.2 c.2 strict) drop)
  else none

def infer (n : Nat) (s : Board) (g : Eight.Board) (d : Nat) :=
  if d/32%128 == 66 then
    match face s (d/4096) with
    | none => some g
    | some p => mark n s g p
  else Eight.stepRow g (d%32) (d/32%128) (d/4096%16777216)

def propagate (n : Nat) (s : Board) : Nat → Nat → Eight.Board → Option Eight.Board
  | 0,_,g => some g
  | m+1,d,g =>
    match infer n s g d with
    | none => none
    | some q => propagate n s m (d >>> 36) q

def yes (s : Board) (g : Eight.Board) (i : Nat) := known s i ||| g.R (slot i)
def free (s : Board) (g : Eight.Board) (i : Nat) :=
  cut (room s i) (g.R (slot i) ||| g.B (slot i))

def branch (n : Nat) (s : Board) (g : Eight.Board) (p : Page) :=
  let (a,b,c) := p
  let i := other a b c
  let j := other b c a
  let k := other c a b
  let u := singles a.2 b.2 c.2
  let y := lower s j
  let z := lower s k
  let strict := taxed s a.2 b.2 c.2 j || taxed s a.2 b.2 c.2 k
  let d := domains s (free s g i) (yes s g i) a.2 b.2 c.2 strict
  ((d.filter fun x => s.all (pairOK i x) && common3 u x y z ≤ n &&
    fits a.2 b.2 c.2 x (lookup s j) && fits a.2 b.2 c.2 x (lookup s k)).map
      fun x => (i,x)::s)

def ordinary (s : Board) (g : Eight.Board) (j : Nat) :=
  let i := 64^j
  if 32 ≤ j || i &&& fixed s != 0 then [s] else
  let r := yes s g i
  next s i (([9,10,11,12].flatMap (quota s (free s g i) r allBits)).map (r ||| ·))

def step (k op z m d : Nat) (s : Board) : List Board :=
  let n := (band k).toNat
  let a := propagate n s m d (Sparse.load s)
  if op == 3 then
    match a with
    | none => []
    | some g => if z == 0 then [s] else ordinary s g (z-1)
  else
    match face s z with
    | none => [s]
    | some p =>
      if op == 2 then if joint k s p then [s] else []
      else if tip p &&& fixed s != 0 then [s]
      else if op == 0 then if enough n s p then [s] else []
      else match a with
        | none => []
        | some g => branch n s g p

def advance (k : Nat) : Nat → Nat → List Board → List Board
  | 0,_,ts => ts
  | _+1,_,[] => []
  | r+1,u,s::ts =>
    let op := u%4
    let z := u/4%32768
    if u%2 == 0 then advance k r (u >>> 17) (push (step k op z 0 0 s) ts)
    else
      let m := u/131072%256
      let d := u >>> 25
      advance k r (d >>> (36*m)) (push (step k op z m d s) ts)
