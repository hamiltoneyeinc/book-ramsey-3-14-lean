module
public import LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.Numbers

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle
abbrev Key:=Nat×Nat×Nat×Nat×Nat×Nat

/-- Sorted incidence columns in priority order, starting with roots 4 and 9. -/
def keys:List Key:=eval%
  let a:=number ")D1ASXJ(v^tioijfnD@Lm#VbYvKA134_1hF+KxMrMKeU*uBgNWY[LG4$sR]+Z8aW`/(J=CaV3WGI,&*.?'omx<12GK]hIXi2_35OgEniLD`Utl16R^4`5_lP%x#M.;GRPq?,g@xfEb$M,Y8ZQ;Zdxxj]O.nnU>.;xpTj:UwKjx-&12PMje03K;9nZ?#Kr[8lUDcmq>OG0Uh;Oet1*YBNcOkPDTOs#^#L:^gRtKi[x)KRi)C_SeJZmFUKqI*8S@O@9bEHXQqr)J.nh*kJl`0Lq/UA3Uw_B3PuJ<eO'e,9YI_0V_V)0j<X*&P^[^/UL27fYQD&ma)2fb5nKD5u(hkMQ2^&.O,+RurNdcgKnrUC>x%o1^Wuc]$=?=#O<S59D+Uq)eCR:deaQQkG,e';=G56p0Pp1E4-)q38*dZ9[-'8=M_(xkjm7BNWEN:;_@uLB4$Am300PIB_CxA0a***@pNw[$(2OUGL/$8<Nqm1R0jDAt`xcG#lEi0?XdPr*t)*@>Ek?9%H@c90'$uUWn>%NbCiDsfm56SDXgiU9iv^B*)ZLC,ml;,thviXDh/?UHEOl)hluT4+qL#AZDrQflHuuZ?vw9*SRb]w<49@uC%%90nC,ivC4;QuPl]X=_n`5ooi^s]<uW]Hwu92Pj`]OW*5G<b'gj^@ohI%o8fL1qd*gJ;B-,t-lFM)BpJ3[TFAM83qZC+0A:?d<*O<+^a1*q*RCUX6AEl<q?&mPi8FPFdimrWucihS-x]x,X0(1%feVc/]:+r$8_ggjJO#j]TR<qaGYC*G5mL&r$%lZu.?rP:]lLI=U`@Stp?+L/<,'Mpk^D4=Rkl*jwS$;1UMJ0DfdLSFg=d[_xon)]g6l^Yv^c<3qm)m:wkxsl*6EhnPlLnrK6#@S>-+,u+^0=vQfmB1Qxv6.5tb'wF1c:vf5_#>/.r0;&Z*,flXQ7'%pbWuWW,Jj./a;e>3#>DK/]8WB(F3:$NTs$IO8W))ZO<gV-;IdCin>hT:bKC(]>?)6+&6pA)eC6[F.4l[0_C>(:DJ&nGg]')mF[=QJ>haG8[.[+tCV.)Zl604qBdH#vlUu_cct7?"
  (List.range 36).map fun i =>
    let col (j:Nat):=(a >>> (192*i+32*j)) % 4294967296
    (col 0,col 1,col 2,col 3,col 4,col 5)

def keyAt (i:Nat):=keys[i]?.getD (0,0,0,0,0,0)
def band (i:Nat):Int:= if i<5 then 3 else if i<15 then 2 else if i<27 then 1 else 0

end LeapsInBounds.Proofs.B314.Triangle

namespace LeapsInBounds.Proofs.B314.Search
open Triangle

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
def pages (s : Board) : List Page :=
  s.flatMap fun a => if wt a.2 != 11 then [] else
    let nb := s.filter (full a)
    nb.flatMap fun b => (nb.filter fun c => b.1 < c.1 && full b c).map (a,b,·)

def pending (s : Board) := (pages s).filter fun p => tip p &&& fixed s == 0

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

def pick (s : Board) :=
  let score (p : Page) :=
    let (a,b,c) := p
    4 * wt (known s (tip p)) + wt (fixed s &&& (other b c a ||| other c a b))
  (pending s).foldr (fun p best => match best with
    | none => some p
    | some q => if score q > score p then best else some p) none

def expand (force : Bool) (limit : Nat) (s : Board) (p : Page) : List Board :=
  let (a,b,c) := p
  let i := other a b c
  let j := other b c a
  let k := other c a b
  let g := singles a.2 b.2 c.2
  let y := lower s j
  let z := lower s k
  let free := cut (cut (room s i) (j ||| k)) (ban limit g (known s i) y z)
  let locked := force && (taxed s a.2 b.2 c.2 j || taxed s a.2 b.2 c.2 k)
  next s i ((domains s free (known s i) a.2 b.2 c.2 locked).filter fun x =>
    common3 g x y z ≤ limit && fits a.2 b.2 c.2 x (lookup s j) &&
      fits a.2 b.2 c.2 x (lookup s k))

def step (limit : Nat) (s : Board) :=
  (pick s).toList.flatMap (expand false limit s)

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
    fun t => Search.wt (g&&&t)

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

def tick (k code:Nat) (s:Board):List Board:=
  let n:=(band k).toNat
  let i:=code%64
  match (pages s)[i]? with
  | none => [s]
  | some p =>
    if 128≤code then
      if joint k s p then [s] else []
    else if tip p &&& fixed s != 0 then [s]
    else if code<64 then
      if enough n s p then [s] else []
    else if fixed s == allBits then [s]
    else expand true n s p

def run (k:Nat):Nat→Nat→List Board→List Board
  | 0,_,ts => ts
  | _+1,_,[] => []
  | n+1,d,s::ts => run k n (d/256) (push (tick k (d%256) s) ts)

def seed (k:Nat):=root (keyAt k)
def branch (k i j:Nat):Option Board:=do
  let n:=(band k).toNat
  let t←(step n (seed k))[i]?
  (step n t)[j]?

end LeapsInBounds.Proofs.B314.Search
