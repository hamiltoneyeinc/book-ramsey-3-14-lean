module

public import LeapsInBounds.Proofs.B314.ChartLast

import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.ChartRows
@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

def Udata : List (List Nat) × List (List (List Nat)) := eval% ((graphs false).run (number "*icL1YTqZrNXdJ9:Wk#)vcjJ),TIhJlB$MUX^]cg$5qCp%IC?*Pl=jMMBX#mhJ5Vf97P;cNn.Y2.5(i?,4u5Wi:4a2Mx8.[SEuSR>]m)x/XMGx`K&WZ3pH%f8%G3w60L,UmaSH_$(2qMrQ;15wm%^<0ZW[JMMY@D8V./9IM^N8^5N^I1KrGIml+@B[w)3h8@Zr2=ml+I#$CHso4W;gd;gBwC>T^TA)V:sd'17k<#Z.Zb(XBTB.h.f@O4X>5Xmx<CD37wd6ZC'n:4HP_SLnd9LW[(6T1*V2Y7)#k1ZvCxMA$n??de:WWYK$$S]fKSQ>B(D:%1pwNrQVf`pa&<%<V1Xm.w3I*wORgfc(IH'tQfn?1D#`ogcodV4t+j%6MDIgkN68-6EuqR11-i%&*rI]stAbm[QRv?%S%x;I,W-=l-'lPf8,GQoaIa(xd7Qxc'>]>re4D95,Mme4^S;E/`<`'I'7ve_eZTNr(0ls5b?.?mnffDPBh_.[?s2>UA9=s2mPg&sv&Sn=9vc5xqJ3kwsjK]0,k%qS;ECqohKBOr#_@Lks5dn$ce?%uL`d0&*>=PgYHGf*H>$#Q.'+3t]R-:?5r0CjvaWLj'0D)<Ms6?+#^E`E2NTbQ;n6s.xb;^D;B];C;YO(/>H;NW.p#@:36j`RL:4xY626dsMH2LBB6A7V_%_C$eb_B8O%70IUSw>;t+[-=p/6J48;d%stW+ueB.Q+bc%bqY7@&_Y>`wD_WZ7:3..VIBpg?OHLWGUe_SN%AOAlaQIf(sk4S/VB*ro#aBM5+=wF816QmcnOf7f?0M8vS*_)40_c865$)JMe*pS7],KjC18K6&H6jNTSxO$>DO`X6;67#d^mp:JN@q&%(7%Z[1dalK+q/XHJ-prF[B`KQ7Q7Zau[qI<Zt.R34w4k`Odi?d)6F&e*=^GEhV@X/@g92;?FBxu&r4`rK><k8V_o-BLavTdGC[Eh;'EU[(e7`4JZ-'e2Bk]gXr``Qv?h#0w2]4SiS=CiE'1glIO$AYdb,&,aZWr+j7'-T$jHKpg_(/xkH5Z/jw^d/o^ut7mGA9kEtYl=@BHTq/2I4A/ha&:&(fV)%43J)aO2NaY`X7%8SH4TZ&883")).1
def U1 := Udata.1[0]!
def U2 := Udata.1[1]!
def U3 := Udata.1[2]!
def U4 := Udata.1[3]!
def U5 := Udata.1[4]!
def U6 := Udata.1[5]!
def Ue1 := Udata.2[0]!
def Ue2 := Udata.2[1]!
def Ue3 := Udata.2[2]!
def Ue4 := Udata.2[3]!
def Ue5 := Udata.2[4]!

theorem Ustage1 :Stage univ 1 U1 U2 Ue1:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inl rfl)
theorem Ustage2 :Stage univ 2 U2 U3 Ue2:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inl rfl)
theorem Ustage3 :Stage univ 3 U3 U4 Ue3:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inl rfl)
theorem Ustage4 :Stage univ 4 U4 U5 Ue4:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inl rfl)
theorem Ustage5 :Stage univ 5 U5 U6 Ue5:=
  stage_of_valid (by decide) (by decide) (chart (by decide +kernel)) (.inl rfl)
theorem Usample {A : M} (h : Avoid A) (ne : (univ : Finset V).Nonempty) :
    Occurs A univ 6 U6 :=
  Ustage5.grow h (Ustage4.grow h (Ustage3.grow h (Ustage2.grow h (Ustage1.grow h (occurs_first h ne)))))
end LeapsInBounds.Proofs.B314.Sample
