module

public import LeapsInBounds.Proofs.B314.Root
public import LeapsInBounds.Proofs.B314.Numbers

import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

abbrev Reader:=StateM Nat
def field (w:Nat) : Reader Nat := do
  let z ← getThe Nat
  set (z >>> w)
  return z % (1 <<< w)

def fields {α:Type} (n:Nat) (p:Reader α) : Reader (List α) :=
  (List.range n).mapM fun _ => p

/-- Upper triangular bits in row order. Adding a first vertex prefixes t bits. -/
def edgeIndex (t i j:Nat):=i*(2*t-i-1)/2+j-i-1
def triangleBits (t:Nat):=t*(t-1)/2

def squareBits (t z:Nat):Nat:= Id.run do
  let mut w:Nat:=0
  for i in [:t] do
    for j in [i+1:t] do
      if z.testBit (edgeIndex t i j) then
        w:=w + (1 <<< (t*i+j)) + (1 <<< (t*j+i))
  return w

def orders : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,l => l.flatMap fun i => (orders n (l.erase i)).map (i::·)

/-- For each labelled graph store a representative and the inverse permutation.
The marked chart fixes the last slot. -/
def dictionary (t:Nat) (marked:Bool) (ys:List Nat) (least:=false) : Array Nat := Id.run do
  let mut table:=Array.replicate (1 <<< triangleBits t) 0
  let n:=t-marked.toNat
  for l in (orders n (List.range n)).reverse do
    let a:=(if marked then l++[n] else l).toArray
    let mut p:Nat:=0
    let mut moves:List (Nat × Nat):=[]
    for i in [:t] do
      p:=p+(i <<< (4*a[i]!))
      for j in [i+1:t] do
        let r:=a[i]!
        let c:=a[j]!
        moves:=(edgeIndex t (min r c) (max r c),edgeIndex t i j)::moves
    for (z,k) in ys.zipIdx do
      let w:=moves.foldl (fun (x:Nat) (i,j) => x+(((z >>> i) % 2) <<< j)) 0
      let v:=k+1+65536*p
      if !least || table[w]! == 0 || v < table[w]! then table:=table.set! w v
  return table

def overflowCode (t z:Nat) : Nat := Id.run do
  let w:=squareBits t z
  let row (i:Nat):=w >>> (i*t)
  for j in [:t] do
    for i in [:j] do
      if (row i).testBit j && ((List.range t).filter fun k =>
          (row i &&& row j).testBit k).length>2 then return 65536*(16*i+j)
  return 0

def graphs (marked:Bool) : Reader (List (List Nat) × List (List (List Nat))) := do
  let vs ← (List.range 6).mapM fun i => do fields (← field 9) (field (triangleBits (i+1)))
  let es ← (List.range 5).mapM fun i => do
    let t:=i+1
    let d:=dictionary (t+1) marked vs[t]!
    -- Sparse choices distinguish permutations of symmetric graphs.
    let mut a:=vs[i]!.toArray.map fun z => (Array.range (1 <<< t)).map fun m =>
      let w:=(z <<< t)+m
      if d[w]! == 0 then overflowCode (t+1) w else d[w]!
    for _ in [:(← field 8)] do
      let j ← field 12
      let p ← field (4*(t+1))
      let u:=j >>> t
      let v:=j % (1 <<< t)
      a:=a.modify u fun b => b.modify v fun q => q % 65536 + 65536*p
    return a.toList.map Array.toList
  return ((vs.zipIdx.map fun (l,i) => l.map (squareBits (i+1))),es)

def Rdata : List (List Nat) × List (List (List Nat)) := eval% ((graphs true).run (number "$n[*7VAu_E`^;pN8<rJc2LGa(-8OX;t@/xe&EUid:==e;3<7_(5`F:HoI$k5/9w2DoTw?(%e5m69q083*Rp)>3a<?8uJk&1MM_mf4/Tk?t7LcT]hCYg7X.VQG>tK?H9K<5hgb9)vG<qvOxr;9&dXIva2;Z,bt+<->bfWZ^/Yo^M^6f?+eo5(3S0FZUhO6&o@*U@Ic@AEi1rbZ`YQgbcY9bgJwa[HnGv1Tmu'[Iex_Joju4xg[pk^.$V_4;3diTL%J%.@x;bxvj-]gJN5sKurLT+*[U@_f>S9W%-K;ZQ&E@7DIO5(xt/<xC:B:8MfObHqggL/u3cdHD&q/qLE>%jCAm35dS/qrIIb]Ot@Fs_Z:qPrt?:i50KU[YT@uXU(2D$P]L;Ic#(msU*9W,fCXTaHp]k.4E0p1M7Yo$c54ix%QAqa6b`S7FF6YxtjO=pkp+/OJlW<Ho*5[[PQ@IX#dC$e]^HOb-Y#^BKwL^w^,igtEuj,Rb^ZZ#E_rnCU:_^^+&>VBrn`*ajs9nTI?RS^L+Z0T2]jb5vS4)CLgjS^d$M::*sd[&vH=]3Fbv-+3LwpQ>vl16d$rj%tFcdhAGqQ8-W:FCCcfE_S_34ckO@`dB4WiP-./IV-BVSu%v=GHr6S/vm;f14XiLT`h1WX';S6Cu.0@7FrHkViC,m2?O<65%BlFZuPER].B4=GuMqhlx_)WBLD;[64B^#Piu[KkiT_Bt,ZdaljQE$S<Rq8='-@V,c<5[uEfU^3FUVgit,qB;vvg_=kj;Zeb1Bd/.U.K:'%UvjEZF<EF(jWPM_@)^4wt^e'(>a6uv$?7.M%Q`I=ig:]YD(NQgvcVMS_Oo[3$lt]6otr0*Vmr^L%M%>)>?o)7ni4&rJ*,0+VP*6mnT/?=Qa<Yqb?Q%mq:(@v<V;MM=a;f'k?XJE)(%C:eT5uj7)7a=V).Dak%UwEfN)pdd(6_jr>l-T^xD>*<x&:=HwUsh/wbL0HGf9/P&+%N*OJgVt&g:d1:>j#ZF[u7@ZD+[0xOb?(bf@+VHW+3KoXp/dxJC)x)6m=>L<B%Aj#sLDG,fFG:f?9HkK%w4P48U9EWi]Bj+$Y,a,:QX.sOkWk)>%P`H5N/.]B6Z,i+m>h/NsP-f:9QltbwWhUe;h9Rna#hg$]GEqGJ5TqP'f`K-[le_d6AioX#u/``%SPklaDwiSTvc=F[uLB/]SH:Tu$W`.(F)[Wn#^Btjp>W0G>kj58RLQ:Khqj.o&S17)[`9B?;bM;qs.[vf&Ug7E..-8LB(i.Wk(;nSc<,J`o@Yx-3`6niY&xEU05Y4i/+3Lcm3vqeQ'p>`Ch>8/Qa`m4L2m40D3fx,Q8=IM$[fHFu_:R]p3F;`hYT^A8;1h'jNTdS%S8oq+mHt@t8g^2swnV=JpV`w.Z0&P7[*Gf$fb5s(A*Pc2;DHOqb7(5;Pa%aQF^-lvi")).1
def R1 := Rdata.1[0]!
def R2 := Rdata.1[1]!
def R3 := Rdata.1[2]!
def R4 := Rdata.1[3]!
def R5 := Rdata.1[4]!
def R6 := Rdata.1[5]!
def Re1 := Rdata.2[0]!
def Re2 := Rdata.2[1]!
def Re3 := Rdata.2[2]!
def Re4 := Rdata.2[3]!
def Re5 := Rdata.2[4]!

theorem chart {t:ℕ} {a b:List ℕ} {e:List (List ℕ)}
    (ok:levelCheck t 2 a b e 0 a.length):valid t 2 a b e :=
  fun _ hi _ hx => levelCheck_use ok (Nat.zero_le _) (by rwa [Nat.zero_add]) hx
theorem early:levelCheck 5 2 R5 R6 Re5 0 40:= by decide +kernel
end LeapsInBounds.Proofs.B314.Sample
