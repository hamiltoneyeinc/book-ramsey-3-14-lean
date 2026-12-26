module
public import LeapsInBounds.Proofs.B314.ShortEight

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Nine
open Finset Base Short
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def dangerous (i t y:ℕ):=
  dot 9 t y == 2 && b y i + digit 9 y (i+1) == 1

def avoid (i t y:ℕ) (d:ℕ) :=
  dangerous i t y && 3 + mass 9 y < d + digit 9 y (i+8) + digit 9 y (i+2)

def banned (r:List ℕ) (i t d:ℕ) := mask (fun y => avoid i t y d) r

def initial (r:List ℕ) (i t:ℕ) :=
  (rows 9 r i t).filter fun z =>
    let d:=wt z.1+z.2
    d+mass 9 t ≤ 12 && z.1 &&& banned r i t d == 0

def base (r:List ℕ) : List Group :=
  (List.range 9).flatMap fun i => (r.filter fun t => mark 9 t i).map fun t => (t,initial r i t)

def valid (r:List ℕ) (t u:ℕ) (x y:Row):=
  let edge:=x.1 &&& mask (· == u) r != 0
  let back:=y.1 &&& mask (· == t) r != 0
  let both:=dot 9 t u + wt (x.1 &&& y.1)
  edge == back && if edge then both + (x.2+y.2-3) ≤ 2 else
    17+both ≤ mass 9 t + wt x.1 + mass 9 u + wt y.1 + min 3 (x.2+y.2)

def reduce (r:List ℕ) (d:List Group) : List Group :=
  d.map fun (t,xs) => (t,xs.filter fun x => d.all fun (u,ys) =>
    t == u || ys.any (valid r t u x))

def colours := [0,1,64,65,4096,4097,4160,4161]

def paint (d:List Group) : List Group :=
  d.map fun (t,xs) => (t,xs.flatMap fun x => (colours.filter fun c => wt c == x.2).map (x.1,·))

def heavy (r:List ℕ) (t:ℕ) := mask (fun z => decide (2 ≤ dot 9 t z)) r

def fullAt (r:List ℕ) (t a i:ℕ) :=
  digit 9 t (i+8)+digit 9 t (i+1)+wt (a &&& col r i) == 2

def score (t:ℕ) (x:Row) := mass 9 t + wt x.1 + wt x.2

/-- On a red pair of tips, every common exterior neighbour has at most
one rim position in common with each tip. Test shared rim pages separately. -/
def pages (r:List ℕ) (t u:ℕ) (x y:Row) (c:ℕ):=
  x.1 &&& y.1 &&& (heavy r t ||| heavy r u) == 0 &&
  (List.range 9).all fun i =>
    !(t.testBit i && u.testBit i) ||
    let a:=fullAt r t x.1 i
    let b:=fullAt r u y.1 i
    let d:=score t x
    let e:=score u y
    (d != 12 || !a || (e == 11 && b)) &&
    (e != 12 || !b || (d == 11 && a)) &&
    (d+e < 22 || c != 2 || a || b)

def agree (r:List ℕ) (t u:ℕ) (x y:Row):=
  let edge:=x.1 &&& mask (· == u) r != 0
  let back:=y.1 &&& mask (· == t) r != 0
  let c:=dot 9 t u + wt (x.1 &&& y.1) + wt (x.2 &&& y.2)
  edge == back && if edge then c ≤ 2 && pages r t u x y c else 17+c ≤ score t x + score u y

def assign (r:List ℕ) (t:ℕ) (x:Row) (d:List Group):List Group:=
  d.map fun (u,ys) => (u,ys.filter (agree r t u x))

def order (d:List Group):= d.insertionSort (fun a b => a.2.length ≤ b.2.length)

def dead (d:List Group):= d.any fun g => g.2.isEmpty

def branch (r:List ℕ) : ℕ → List Group → Bool
  | 0,d => dead d
  | _+1,[] => false
  | k+1,(t,xs)::d => xs.all fun x =>
    let a:=assign r t x d
    dead a || branch r k (order a)

def sorted : List ℕ → ℕ → Bool
  | [],_ => true
  | a::r,m => (r.head? != some a || m.testBit 0 || !m.testBit 6) && sorted r (m/64)

def canonical (r:List ℕ) (z:Row) := sorted r z.1 && sorted [0,0,0] z.2

def swap : List Group → List Group
  | a::b::ds => b::a::ds
  | ds => ds

def stages (r:List ℕ) : List Group → List (List Group)
  | [] => []
  | (t,xs)::d => (xs.filter (canonical r)).map fun x => order (assign r t x d)
