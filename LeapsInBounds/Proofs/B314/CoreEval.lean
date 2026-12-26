module
@[expose] public section
namespace LeapsInBounds.Proofs.B314.CoreEval

abbrev Key:=Nat×Nat×Nat×Nat×Nat×Nat

def keys : List Key := [
  (2215647823,271819888,365184896,3860363264,4162813952,4292870144),
  (336622663,540641400,650252160,3340529664,4162813952,4292870144),
  (336098375,571181176,619712384,3340529664,4162813952,4292870144),
  (70792263,806471800,650252160,3340529664,4162813952,4292870144),
  (102241423,806463728,618811136,3340529664,4162813952,4292870144),
  (202390087,303268984,365184896,3860363264,4162813952,4292870144),
  (70791751,303268984,365184896,3860363264,4162813952,4292870144),
  (102240847,271819888,365184896,3860363264,4162813952,4292870144),
  (101751367,403907704,365184896,3860363264,4162813952,4292870144),
  (336607815,540640376,633489280,3323754496,4162813952,4292870144),
  (336607815,571704440,618940288,3340269568,4162813952,4292870144),
  (101757511,272303224,365184896,3860363264,4162813952,4292870144),
  (70785607,806462584,633489280,3323754496,4162813952,4292870144),
  (101751367,806560888,618940288,3340269568,4162813952,4292870144),
  (202902095,540136560,700589952,3457955840,4028612608,4292870144),
  (202382631,272048696,365446080,3859840000,4162813952,4292870144),
  (137891111,273912376,461644736,3961011200,4028612608,4292870144),
  (202381903,271819888,365184896,3860363264,4162813952,4292870144),
  (101751079,272048696,365446080,3859840000,4162813952,4292870144),
  (70294087,403907704,365184896,3860363264,4162813952,4292870144),
  (101718607,271819888,365184896,3860363264,4162813952,4292870144),
  (70269511,303268984,365184896,3860363264,4162813952,4292870144),
  (336600359,540254776,633619392,3323493376,4162813952,4292870144),
  (68205127,272303224,365184896,3860363264,4162813952,4292870144),
  (70294087,806560888,633620352,3323492352,4162813952,4292870144),
  (202394919,540250680,700720064,3457694720,4028612608,4292870144),
  (336599631,540255344,633620352,3323492352,4162813952,4292870144),
  (70293799,139928120,260588480,4094721024,4162813952,4292870144),
  (70262055,139928120,260588480,4094721024,4162813952,4292870144),
  (70294822,139928120,260588480,4094721024,4162813952,4292870144),
  (137383207,273912376,461644736,3961011200,4028612608,4292870144),
  (68197671,272048696,365446080,3859840000,4162813952,4292870144),
  (70294675,274145564,394805728,3826286080,4162813952,4292870144),
  (137383571,542347548,730079712,3424140800,4028612608,4292870144),
  (70293799,274145848,394806208,3826285568,4162813952,4292870144),
  (137383207,542347832,730080192,3424140288,4028612608,4292870144)]
def keyAt (i:Nat):=keys[i]?.getD (0,0,0,0,0,0)
def band (i:Nat):Int:= if i<5 then 3 else if i<15 then 2 else if i<27 then 1 else 0
abbrev Col := Nat × Nat
abbrev Board := List Col
abbrev Page := Col × Col × Col

def allBits := ((1 <<< 192) - 1) / 63
def wt (x : Nat) := x % 63
def cut (x y : Nat) := x - (x &&& y)
def fixed (s : Board) := s.foldr (fun r t => r.1 ||| t) 0
def known (s : Board) (i : Nat) :=
  s.foldr (fun r t => if r.2 &&& i == 0 then t else r.1 ||| t) 0

/-- Drop the largest slots until only the requested initial segment remains. -/
def trim : Nat → Nat → Nat
  | 0,m => m
  | n+1,m => trim n (m - (1 <<< m.log2))

/-- Split by complete columns, then take one initial segment per class. -/
def choose : List Nat → Nat → Nat → List Nat
  | [],s,k => if k ≤ wt s then [trim (wt s-k) s] else []
  | c::cs,s,k =>
    if k == 0 then [0] else
    if k == wt s then [s] else
    if wt s < k then [] else
    let l := cut s c
    let r := s &&& c
    if l == 0 || r == 0 then choose cs s k else
    (List.range (min k (wt l) + 1)).flatMap fun i =>
      (choose cs l i).flatMap fun x => (choose cs r (k-i)).map (x ||| ·)

def pairOK (i x : Nat) (r : Col) : Bool :=
  if r.2 &&& i == 0 then wt (x &&& r.2) + 17 ≤ wt x + wt r.2
  else wt (x &&& r.2) ≤ 2

def full (r t : Col) : Bool := wt t.2 == 11 && r.2 &&& t.1 != 0 && wt (r.2 &&& t.2) == 2

def other (a b c : Col) := cut (b.2 &&& c.2) a.1
def tip (p : Page) := other p.1 p.2.1 p.2.2
def quota (s : Board) (free yes g n : Nat) : List Nat :=
  let used := wt (g &&& yes)
  if used ≤ n then choose (s.map Prod.snd) (g &&& free) (n-used) else []

def domains (s : Board) (free yes a b c : Nat) (strict : Bool) :=
  let u := quota s free yes (cut a (b ||| c))
  let v := quota s free yes (cut b (c ||| a))
  let w := quota s free yes (cut c (a ||| b))
  let d := quota s free yes (cut allBits (a ||| b ||| c))
  let prod (i j k l : Nat) := (u i).flatMap fun x => (v j).flatMap fun y =>
    (w k).flatMap fun z => (d l).map fun t => yes ||| x ||| y ||| z ||| t
  if strict then prod 3 1 1 4 else
  prod 2 1 1 5 ++ prod 3 1 1 4 ++ prod 2 1 1 4 ++ prod 3 0 1 5 ++ prod 3 1 0 5

def available (s : Board) (i : Nat) :=
  cut allBits (fixed s ||| i)

def next (s : Board) (i : Nat) (xs : List Nat) : List Board :=
  (xs.filter fun x => s.all (pairOK i x)).map fun x => (i,x)::s

def lookup (s : Board) (i : Nat) := (s.find? fun r => r.1 == i).map Prod.snd
def lower (s : Board) (i : Nat) := (lookup s i).getD (known s i)
def singles (a b c : Nat) :=
  cut a (b ||| c) ||| cut b (c ||| a) ||| cut c (a ||| b)
def common3 (g x y z : Nat) :=
  wt (g &&& (x &&& y)) + wt (g &&& (y &&& z)) + wt (g &&& (z &&& x))

def ban (limit g x y z : Nat) :=
  if common3 g x y z == limit then cut (g &&& (y ||| z)) x else 0

def fee (a b c x : Nat) : Int :=
  9 - (wt (a &&& x) : Int) - wt (b &&& x) - wt (c &&& x)

def fits (a b c x : Nat) : Option Nat → Bool
  | none => true
  | some y =>
    let loss := (wt x : Int) + wt y - 17 - wt (x &&& y)
    fee a b c x + fee a b c y + loss ≤ 1

def removeFull (s : Board) (i r : Nat) :=
  s.foldr (fun a z =>
    if a.2 &&& i != 0 && wt (r &&& a.2) == 2 then a.2 ||| z else z) 0

def room (s : Board) (i : Nat) :=
  cut (available s i) (removeFull s i (known s i))

def cover (i r : Nat) : Board → Nat → Nat
  | [],f => wt f
  | a::s,f =>
    let n := cover i r s f
    let cost := 2 - wt (r &&& a.2)
    if a.2 &&& i != 0 && cost < n && cost < wt (a.2 &&& f) then
      min n (cost + cover i r s (cut f a.2))
    else n

def credit (s : Board) (i r f : Nat) :=
  let blue := s.filter fun a => a.2 &&& i == 0
  let pay (a : Col) := wt a.2 + wt (cut r a.2)
  blue.all fun a =>
    (17 ≤ pay a || 17 ≤ pay a + cover i r s (cut f a.2)) &&
    (s.length < 8 || 10 < s.length || blue.all fun b =>
      a.1 ≤ b.1 || 34 + wt r ≤ pay a + pay b + 11 ||
      34 + wt r ≤ pay a + pay b + 11 + cover i r s (cut f (a.2 ||| b.2)))

def taxed (s : Board) (a b c i : Nat) : Bool :=
  match lookup s i with
  | none => false
  | some x => decide (0 < fee a b c x)

def reserve (t g n : Nat) := if wt (t &&& g) ≤ n then t &&& g else 0
def testSlots (t a b c : Nat) (strict : Bool) :=
  4 ≤ wt (t &&& cut allBits (a ||| b ||| c)) &&
  (if strict then 3 else 2) ≤ wt (t &&& cut a (b ||| c)) &&
  (!strict || (1 ≤ wt (t &&& cut b (c ||| a)) && 1 ≤ wt (t &&& cut c (a ||| b))))

def pins (t a b c : Nat) (strict : Bool) :=
  reserve t (cut allBits (a ||| b ||| c)) 4 |||
  reserve t (cut a (b ||| c)) (if strict then 3 else 2) |||
  (if strict then reserve t (cut b (c ||| a)) 1 ||| reserve t (cut c (a ||| b)) 1 else 0)

def enough (n : Nat) (s : Board) (p : Page) :=
  let (a,b,c) := p
  let i := tip p
  let j := other b c a
  let k := other c a b
  let y := lower s j
  let z := lower s k
  let g := singles a.2 b.2 c.2
  let r := known s i
  let f := cut (cut (room s i) (j ||| k)) (ban n g r y z)
  let t := r ||| f
  let good := taxed s a.2 b.2 c.2 j || taxed s a.2 b.2 c.2 k
  let q := r ||| pins t a.2 b.2 c.2 good
  common3 g r y z ≤ n && testSlots t a.2 b.2 c.2 good &&
    (s.all fun u => u.2 &&& i == 0 || wt (q &&& u.2) ≤ 2) && credit s i q (cut f q)

def spread (m : Nat) :=
  (List.ofFn fun i : Fin 32 => if m.testBit i.val then (64:Nat)^i.val else 0).sum

def start (a b c x y z : Nat) : Board :=
  [(b &&& c &&& y,a),(c &&& a &&& z,b),(a &&& b &&& x,c),
   (cut (b &&& c) y,x),(cut (c &&& a) z,y),(cut (a &&& b) x,z)]

def root:Key→Board
  | (a,b,c,x,y,z) => start (spread a) (spread b) (spread c) (spread x) (spread y) (spread z)

/-- Each nonempty subfamily needs at least as many available slots as
its union in the census. Dual constraints count simultaneous hits. -/
def bins (g x y z:Nat):List Nat:=
  [x,y,z,x|||y,x|||z,y|||z,x|||y|||z,x&&&y,x&&&z,y&&&z,x&&&y&&&z].map
    fun t => wt (g&&&t)

abbrev Shape:=List Nat × List Nat × List Nat × List Nat
def shape:Key→Shape
  | (a,b,c,x,y,z) =>
    (bins (cut a (b|||c)) x y z,bins (cut b (c|||a)) x y z,
     bins (cut c (a|||b)) x y z,bins (cut allBits (a|||b|||c)) x y z)

def under:List Nat→List Nat→Bool
  | [],[] => true
  | x::xs,y::ys => x≤y && under xs ys
  | _,_ => false

def within:Shape→Shape→Bool
  | (a,b,c,d),(e,f,g,h) => under a e && under b f && under c g && under d h

def turns:Key→List Key
  | (a,b,c,x,y,z) => [(a,b,c,x,y,z),(b,c,a,y,z,x),(c,a,b,z,x,y),
    (b,a,c,y,x,z),(a,c,b,x,z,y),(c,b,a,z,y,x)]

def widen:Key→Key
  | (a,b,c,x,y,z) => (spread a,spread b,spread c,spread x,spread y,spread z)

def projections (k:Nat):List Shape:=
  ((List.range 36).filter (k≤·)).flatMap fun i => (turns (widen (keyAt i))).map shape

def upper (s:Board) (i:Nat):=(lookup s i).getD (known s i ||| room s i)
def sample (u:Board→Nat→Nat) (s:Board) (r:Page):Key:=
  let (a,b,c):=r
  (a.2,b.2,c.2,u s (other a b c),u s (other b c a),u s (other c a b))

def joint (k:Nat) (s:Board) (r:Page):Bool:=
  let lo:=shape (sample lower s r)
  let hi:=shape (sample upper s r)
  (projections k).any fun t => within lo t && within t hi

/-- Least significant byte first. Each byte selects a page and a rule.
A failed check retains the board. A singleton replaces the work item. -/
def push (ts rest:List Board):List Board:=
  match ts with
  | [t] => t::rest
  | _ => ts++rest
def seed (k:Nat):=root (keyAt k)

namespace Eight
def allBits : Nat := (64^32-1)/63
def atBit (m i : Nat) := m &&& 64^i != 0

/-- Two symmetric lower bounds, for the red and the non-red entries. -/
structure Board where
  R : Nat → Nat
  B : Nat → Nat

def post (g : Nat → Nat) (i a j : Nat) :=
  if j == i then g j ||| a else if atBit a j then g j ||| 64^i else g j

def stamp (b : Board) (i a d : Nat) : Board := ⟨post b.R i a, post b.B i d⟩
def fixRow (b : Board) (i r : Nat) := stamp b i r (cut allBits r)
def blank : Board := ⟨fun _ => 0, fun i => 64^i⟩
structure Cover where
  area : Nat
  twice : Nat
  cost : Nat
  clash : Bool

def push (c : Cover) (r m n : Nat) : Cover :=
  ⟨c.area ||| m, c.twice ||| (c.area &&& m), c.cost + (n - wt (r &&& m)),
    c.clash || n < wt (r &&& m)⟩

/-- Six-bit fields select red neighbours. Field 33 selects the degree cap. -/
def cover (g : Board) (r : Nat) : Nat → Nat → Cover
  | 0, _ => ⟨0,0,0,false⟩
  | n+1, z =>
    if z == 0 then ⟨0,0,0,false⟩ else
    let k := z%64-1
    let c := cover g r n (z/64)
    if 32 ≤ k then push c r allBits 12 else
    if atBit r k then push c r (g.R k) 2 else c

/-- Outside a complete blue row we need 17 minus its degree. Two extra
indices request the degree lower bound or just saturate red caps. -/
def demand (g : Board) (i j : Nat) : Nat × Nat :=
  if j == 32 then (0,9) else
  if j < 32 && i != j && atBit (g.B i) j then
    let m := cut allBits (g.B j)
    (m,17 - wt m)
  else (allBits,0)

def boundRow (g : Board) (i m need : Nat) (c : Cover) : Option Board :=
  let r := g.R i
  let can := cut allBits (r ||| g.B i)
  let force := cut can (m ||| c.area)
  let bound := wt (cut r m) + wt force + c.cost
  if c.clash || bound < need then none else
  if bound == need then some (stamp g i force (can &&& ((m &&& c.area) ||| c.twice))) else some g

def stepRow (g : Board) (i j z : Nat) : Option Board :=
  if j < 34 then
    let d := demand g i j
    boundRow g i d.1 d.2 (cover g (g.R i) 4 z)
  else
    let k := j-34
    if k < 32 && 2 < wt (g.R i &&& g.R k) then
      if atBit (g.R i) k then none else some (stamp g i 0 (64^k))
    else some g

end Eight

namespace Sparse
def load : Board → Eight.Board
  | [] => Eight.blank
  | (i,x)::s => Eight.fixRow (load s) (i.log2 / 6) x

end Sparse

namespace Tight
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

end Tight

namespace Wide
def fits (i r f : Nat) (c : Col) : Bool :=
  if c.2 &&& i == 0 then
    17 ≤ wt c.2 + wt (cut r c.2) + min (12 - wt r) (wt (cut f c.2))
  else wt (r &&& c.2) ≤ 2

def fill (s : Board) (i : Nat) : Board → Nat → Nat → List Board
  | [],r,f =>
    next s i (([9,10,11,12].flatMap (quota s f r allBits)).map (r ||| ·))
  | c::cs,r,f =>
    if 12 < wt r || wt r + wt f < 9 then [] else
    let a := f &&& c.2
    let top := 2 - wt (r &&& c.2)
    if c.2 &&& i == 0 || wt a ≤ top then fill s i cs r f else
    if !(s.all (fits i r f)) then [] else
    let d := cut f c.2
    (List.range (top+1)).flatMap fun k =>
      if wt r + k + wt d < 9 then [] else
      (choose (s.map Prod.snd) a k).flatMap fun x => fill s i cs (r ||| x) d

def place (mask : Nat) (c : Col) : Board → Board
  | [] => [c]
  | a::cs => if wt (a.2 &&& mask) ≤ wt (c.2 &&& mask) then c::a::cs
    else a::place mask c cs

def order (s : Board) (mask : Nat) := s.foldr (place mask) []

def ordinary (s : Board) (g : Eight.Board) (j : Nat) :=
  let i := 64^j
  if 32 ≤ j || i &&& fixed s != 0 then [s] else
  let r := Tight.yes s g i
  let f := Tight.free s g i
  fill s i (order s (r ||| f)) r f

def step (k op z m d : Nat) (s : Board) :=
  if op == 3 && z != 0 then
    match Tight.propagate (band k).toNat s m d (Sparse.load s) with
    | none => []
    | some g => ordinary s g (z-1)
  else Tight.step k op z m d s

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

end Wide

abbrev advance := Tight.advance
abbrev wideAdvance := Wide.advance
