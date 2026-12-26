module
public import LeapsInBounds.Proofs.B314.EightLive

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def allBits : ℕ := (64^32-1)/63
def atBit (m i : ℕ) := m &&& 64^i != 0

/-- Two symmetric lower bounds, for the red and the non-red entries. -/
structure Board where
  R : ℕ → ℕ
  B : ℕ → ℕ

def post (g : ℕ → ℕ) (i a j : ℕ) :=
  if j == i then g j ||| a else if atBit a j then g j ||| 64^i else g j

def stamp (b : Board) (i a d : ℕ) : Board := ⟨post b.R i a, post b.B i d⟩
def fixRow (b : Board) (i r : ℕ) := stamp b i r (cut allBits r)
def blank : Board := ⟨fun _ => 0, fun i => 64^i⟩

def expand (t : ℕ) := mask (fun i => t.testBit i) (List.range 8)
def outsideRow (t : ℕ) (r : Row) := 64 * expand t + 64^9 * r.2 + 64^13 * r.1
def rimRow (i : ℕ) := 1 + 64 * mask (fun j => j == (i+7)%8 || j == (i+1)%8)
  (List.range 8) + 64^13 * col a8 i
def wheel := (List.range 8).foldl (fun g i => fixRow g (i+1) (rimRow i))
  (fixRow blank 0 (64*((64^12-1)/63)))
def tips (c d : ℕ) := fixRow (fixRow wheel 13 (outsideRow 51 (left,c))) 14 (outsideRow 102 (right,d))
def extend (g : Board) (x y : ℕ) := fixRow (fixRow g 20 x) 28 y

structure Cover where
  area : ℕ
  twice : ℕ
  cost : ℕ
  clash : Bool

def push (c : Cover) (r m n : ℕ) : Cover :=
  ⟨c.area ||| m, c.twice ||| (c.area &&& m), c.cost + (n - wt (r &&& m)),
    c.clash || n < wt (r &&& m)⟩

/-- Six-bit fields select red neighbours. Field 33 selects the degree cap. -/
def cover (g : Board) (r : ℕ) : ℕ → ℕ → Cover
  | 0, _ => ⟨0,0,0,false⟩
  | n+1, z =>
    if z == 0 then ⟨0,0,0,false⟩ else
    let k := z%64-1
    let c := cover g r n (z/64)
    if 32 ≤ k then push c r allBits 12 else
    if atBit r k then push c r (g.R k) 2 else c

/-- Outside a complete blue row we need 17 minus its degree. Two extra
indices request the degree lower bound or just saturate red caps. -/
def demand (g : Board) (i j : ℕ) : ℕ × ℕ :=
  if j == 32 then (0,9) else
  if j < 32 && i != j && atBit (g.B i) j then
    let m := cut allBits (g.B j)
    (m,17 - wt m)
  else (allBits,0)

def boundRow (g : Board) (i m need : ℕ) (c : Cover) : Option Board :=
  let r := g.R i
  let can := cut allBits (r ||| g.B i)
  let force := cut can (m ||| c.area)
  let bound := wt (cut r m) + wt force + c.cost
  if c.clash || bound < need then none else
  if bound == need then some (stamp g i force (can &&& ((m &&& c.area) ||| c.twice))) else some g

def stepRow (g : Board) (i j z : ℕ) : Option Board :=
  if j < 34 then
    let d := demand g i j
    boundRow g i d.1 d.2 (cover g (g.R i) 4 z)
  else
    let k := j-34
    if k < 32 && 2 < wt (g.R i &&& g.R k) then
      if atBit (g.R i) k then none else some (stamp g i 0 (64^k))
    else some g

/-- One 36-bit instruction contains the row, the demand, and up to four caps.
Only deductions used by a contradiction have to be replayed. -/
def refute : ℕ → Board → ℕ → Bool
  | 0, _, _ => false
  | n+1, g, t =>
    if t == 0 then false else
    match stepRow g (t%32) (t/32%128) (t/4096%16777216) with
    | none => true
    | some b => refute n b (t/68719476736)
