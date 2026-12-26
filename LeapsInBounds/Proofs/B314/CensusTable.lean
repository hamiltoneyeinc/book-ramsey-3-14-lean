module
public import LeapsInBounds.Proofs.B314.RankTable

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Cover
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

abbrev T := ℤ × ℤ × ℤ
abbrev Row := T × T
abbrev Mode := ℤ × ℤ × ℤ × ℤ

def digits : List T := [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
def code (t : T) := (t.1 + 2*t.2.1 + 4*t.2.2).toNat

def group : ℕ → ℕ → ℤ → ℤ → ℤ → List (List T)
  | 0,_,x,y,z => if x == 0 && y == 0 && z == 0 then [[]] else []
  | n+1,k,x,y,z => digits.flatMap fun t =>
    if k ≤ code t && t.1 ≤ x && t.2.1 ≤ y && t.2.2 ≤ z &&
        x - t.1 ≤ n && y - t.2.1 ≤ n && z - t.2.2 ≤ n then
      (group n (code t) (x-t.1) (y-t.2.1) (z-t.2.2)).map (t :: ·)
    else []

def base : List Row := [((0,1,1),(0,1,1)),((1,0,1),(1,0,1)),((1,1,0),(1,1,0)),
  ((0,1,1),(0,0,0)),((1,0,1),(0,0,0)),((1,1,0),(0,0,0))]
def block (t : T) (l : List T) := l.map (t,·)
def join (a b c d : List T) := base ++ (block (1,0,0) a ++
  (block (0,1,0) b ++ (block (0,0,1) c ++ block (0,0,0) d)))

def read : Key → V → Row
  | (a,b,c,x,y,z),i => ((readBit a i,readBit b i,readBit c i),
                         (readBit x i,readBit y i,readBit z i))
def twists : List (T → T) := [id,fun (x,y,z) => (y,z,x),fun (x,y,z) => (z,x,y),
  fun (x,y,z) => (y,x,z),fun (x,y,z) => (x,z,y),fun (x,y,z) => (z,y,x)]
def stamp (l : List Row) := (l.map fun r => 1 <<< (5 * (code r.1 + 8*code r.2)) : List ℕ).sum
def entries (i : ℕ) := List.ofFn (read (keyAt i))
def found (l : List Row) := twists.any fun f =>
  let r := l.map (Prod.map f f)
  (List.range 36).any fun i => stamp r == stamp (entries i) && r.isPerm (entries i)

def options : List Mode := [(11,2,2,4),(11,2,2,5),(10,2,2,4),(11,1,2,5),(11,2,1,5)]
def fee (m : Mode) := 9 - m.2.1 - m.2.2.1 - m.2.2.2
def blank (m : Mode) := m.1 - 7 + fee m
def dot (u v : T → ℤ) (l : List T) := (l.map fun t => u t * v t).sum
def fits (x y : Mode) (s : ℤ) : Bool :=
  let loss := x.1+y.1-18-s
  0 ≤ loss && fee x + fee y + loss ≤ 1

def X (t : T) := t.1
def Y (t : T) := t.2.1
def Z (t : T) := t.2.2
def test (x y z : Mode) (a b c d : List T) :=
  let total (u v : T → ℤ) := dot u v a + dot u v b + dot u v c + dot u v d
  !(fits x y (total X Y) && fits y z (total Y Z) && fits z x (total Z X)) ||
    found (join a b c d)
def trial (x y z : Mode) :=
  !(fee x + fee y + fee z ≤ 1) ||
  (group 7 0 (x.2.2.2-2) (y.2.2.1-1) (z.2.1-1)).all fun a =>
  (group 7 0 (x.2.1-1) (y.2.2.2-2) (z.2.2.1-1)).all fun b =>
  (group 7 0 (x.2.2.1-1) (y.2.1-1) (z.2.2.2-2)).all fun c =>
  (group 5 0 (blank x) (blank y) (blank z)).all fun d => test x y z a b c d

def chunk (b : Bool) :=
  options.all fun x => options.all fun y => options.all fun z =>
    (fee x + fee y + fee z == 0) != b || trial x y z

theorem normal : chunk true := by decide +kernel
theorem exceptional : chunk false := by decide +kernel

theorem checked {x y z : Mode} (hx : x ∈ options) (hy : y ∈ options) (hz : z ∈ options) :
    trial x y z := by
  have check (b : Bool) : chunk b := by cases b <;> [exact exceptional; exact normal]
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (check (fee x + fee y + fee z == 0)) x hx) y hy) z hz
  simpa using e

end LeapsInBounds.Proofs.B314.Triangle.Cover
