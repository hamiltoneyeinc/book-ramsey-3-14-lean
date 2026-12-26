module

public import LeapsInBounds.Proofs.B314.Transfer
public import LeapsInBounds.Proofs.B314.Extension

import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.ChartRows
import all LeapsInBounds.Proofs.B314.Charts
import all LeapsInBounds.Proofs.B314.Extension
import all LeapsInBounds.Proofs.B314.Transfer
import all LeapsInBounds.Proofs.B314.Subtotals
import all LeapsInBounds.Proofs.B314.Prices
import all LeapsInBounds.Proofs.B314.Flags
@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

def triangle6 (x:ℕ) : ℕ := Id.run do
  let mut z:=0
  for i in [:6] do
    for j in [i+1:6] do
      if x.testBit (6*i+j) then z:=z + (1 <<< edgeIndex 6 i j)
  return z

/-- Two symmetric representatives use the alternative relabelling. -/
def orbitCode : List ℕ := eval%
  let d:=dictionary 6 false (U6.map triangle6) true
  ((R6.map fun x => d[triangle6 x]! - 1).set 121 138329456683).set 123 142623375416

def ceilingData : ℕ := (eval% ((coefficients 418 0).run (number "%i;FW(VXiW=E0/etvruQ2-^Z#oPQ#cC#X->gGpV]QTa7Y,E8?$2)XSajs92-^[N$G+C8f;9fVA195Gv0^%+]6t-8crX%MSup/ifOd&ML;S5W3joLxW90'jqUt(8JDJVq^A^n6_SG>KHvDNH$MnU9-?UFP#w=;4k0#B%[&2KG?X(fGpZGSSW/K>PR?iI5;7711<+-7%[+D6JRZl`eQeBq+oA]-QQ$D[*=k8v@ws=X_,iHiTNKM/<VpTB%ruvpGOuO3-(2uXF?6+uBMY6u+9-Lb3RRMRDCl+;rA5`c;M($*&7.3_3Tix@;ZI,qq9CIMLRuj`kJqX;c^VMXOaW#0=ntOhu1$Ds6O*#DZ&3<NU.Lwec^A2R1CFraZ_[`xA^bQBTgW:AU0eUk;C9RX)Cs@o]T:[tvU<STC9_gYO5MV%]r7(pEDLLlTVCrk`Av&wThe$sbgirC0w'-r`%a@wI0pWKkn,d(4L3[Z&%Tngg$Z+i/>r82C&&`f@I5`Y0NQ11,wiW^0lCOC(eYxn.D/L*kmEa`P*8aQLwEuuU(w]rF(ixCh6I]l33?6jWOxB&Ks=23^Q)XU8o<dMo8,Kg#f?QD@%mw(^QK.p80fOhC^NWs$9:CKHZ+`MF]o8S/A)N+=%1xaaJGA`Ah[x_D,T>2:MXin3PMg*k;/%Rgldp5.EKiE]=KL4ZG.W`>l'I]B)5D5E>UN`c(:SR[4=/<fhkMvZA8_gWY]n/t<&$,GB$>JChEXrPWL'b]wwIEV&eDC-*@w?tCJNf5lgIxDlgbHd'H$5Hq*eYhKaOY5#A1xq^Yu6R=)PYF),TP;=f3&HhSbQ0-A[(S#f1k/Nr2YaBOX_f*p22c[.NZ#V:Hw`)MW);r@t6o6,#RS)A73)_3Q,9EXA>E^C5n=/b'x8rs.;Jtp#dVX%,'pPl?=c)]S<;W4Crw7:B:@#]Fa;MeKdF^+[L=hwd=Nq;E$IeR@]VWChY<;XN;')gI'pKZ^g9d,qpe+l)^39rbL?/c$M<8b5SVdPUnZY78uS@Vxt7sJ^j_o;(rH-I_EP`0VFA/p[UlNv7_x2*rWb15W.*s_fC7;hgIG/DC8SS-fsEjduB]S`KD(5=2h=C%eCLW8rp]x'?a60$r1S7K2.^QF9'3EOQH7$;>:0jRjP2-^>c#Vib=_e;l>2F=?wbaqRBM+(6uVtC(kt8tKXYSS0w)B^7?bQ6s^4$_NuCEjGgEH1n;?,bmOVX64<4B4;fI'n.,w'L^7:c<v3RigY)MaOq2IZienUI<rc+O,e.tDbQ)c1`]b8=.55Qq=2>dweq&>V)H[0K<nicW@4@sq9&-[B066w^,j>KD8N,PC6+)u6lW4kI]6pftnP^w,'u5hD#*)@h(95aUC7W8w/SIbSB.F2BvV4o[^`Vh-u'B>sFhw0aK&B,;JQ>tAJe$3/bwsRcq-M+xKxDcC<<t@Zl4#B>QV.Vv.nFmJ7*=]*JOFjk9>5Xg5efjkxbj131-]XmhboRQ5e?4[Q605XxmxR5%b=/EY'EXVV(%alj%[Rk-e&8cC5,9T8Cn]?FA``<9:$2qTjeOKS='1du:fSX7(@o)_rh&npYs]9xF+#gJ%J0:?qk#FoJig60YHi&[mEJTs0J-?GSkY&YJm#BS+fgMFAv]H>j,d$JDlJo41HZCS^DFg:o2wPBxn-8<iv*_63(6r%p6s(dVPK#]c(KW_S/8nb2hWmVqK:5XT[CV?Y;<07gkI%_FO#bI.SGHxo/qmRPIuqb],<P`+rDF(oBOjpuLEIS4EI(&KPA7n9<Lk(6^=X@PI6WdJ>D>>>fZwO4_VE__L)@gM0q@P+2#Y6)JAn=i=CJ3m:K@wx_GSXJ#ese_'8prqB%]:mQ_1d;7ktJ:IB,mYVO)e4'OGsn7)8_eB2#eb2J;I*?6fn+-j5G;Or;$VK5o]bf2aD`Y8DE`Of=b*<@]kx__GD/5b(lGHC6k67IjkZgkrT>FZ1X'46iTdRb,fBJQ((tqoVv@xuf+(ZR`s?t2ToBUS:%COD_f1J/Bd0haa+&UbP.0@7$MAvCZxTiZ:>uS#%OBFjJ&J+od0NP)Ra*]cP%#.B,_SQC=5Ik4pnjw0??@]r1QoRW`up+]rBw6as_I)3OQF8;`=OaHk`Ac>l(O=JMErjW,S.vEdi/H$G8WVG/t[?9F35He;-FP'v484`ha]3>/vM:KR#/],u?@0+GflGRr0B:eS0g)Yg0WmSvZKovB'b`&P)P+6`E%`3mWtP1$kH&5e%=-uicDMZDhAs+tO3XDvg^vWaEk-D^+RDbU+d<Ro`1@,dW#,5$Xi[NuZi+qSu'O7Z2+90qNG=Q5D8hln^iv7AS&kniNNW@ZDQo9F7OSL657P[=f8JBUm0n7B9[708Yp5)up['q^`%.Msc=WtTh<m27aOew9kxSJM_ACIw>BwAVD1;3,;#_bVG(90>Cc,#H@F2<#`]4L&h_9$.U)-/D98qBbpXxkaeA>C.mW=XxDfA2A7qc2NkA2p:ADo%;5dm@ZxO9.qb>CrhYJBKkCm_.JmmNqC..mfHC%U45M$Jd%/abA^`I'u?$^W+c%<q1'il'P=*q.#l9g;]IKb#%;LAkK+dlJbBpOw>S22DV*E[;<>P1YR;1,i5q5[%-.?8Kn+D-7=-U_M</6.,IK#1XM:A:^vF]G$'Ar0p_7>@uIm;ipUjYk?9qc5s5i?Ga'+xJZqiEv4q_#q9*pU^GZ=)wD<UDD<6DAr#3JNS0i390vNYE/-;Mi0e6pGnB3pJF74+x=wJP`8?VIXio(YsTc4qQx-0^,Y+^1f,m4cbw?j[QS5s6mFITUt%[h9kr3ZreBdrsCrtD?kU(SwA`rWGBhf0/=EX_rXScv+abNM+N?gPtZU(:jxt/,bA+)GlgcEBi&2*].dVnCXu6fC17mOcL+^BkZ[5VvI-K6Tw/WP7><OVS5E/QUq3[Vw7ZAIuW8^J91@3emq;L]]A)of^7?^9w;pdF7SG,E^wF`5.ng:GiCcKqmMaXkCv<l`-HqT>8]gRV@)`2`(D*'^D#++vbl3C+`[Sf?KhkARCL]6/Bf-Ck%>;id8;I7-U'#e_Jt']bA=NXvo>B/N^sTC,:ivxiOR?_qU/bSUrwk3*<>MxPT'tMS;/pbXB.7(B[:GmJqMR'<'eV+WV+Z^&Zbgm,NN:InKJ;/8C>=9dRG$wgYUYMst%2u;CWe)J87$d%%a0ZEf_6(UGLCq3X36Z<HC]OkCG^;VnrJ<s+F3v*eoeij=gSbfcLe[T*j`rBTjHDp%c8wKWE&%TQ'dNebQ/Wmk2Z<'J13Mhr:ilOtQ?l3clx$.qS@B(Q$R'@iXEgC+v#<BD_T&Mfd),PUgJ:D7wX95CY%IE,2n%n/p(Xhchf-%2Woj?lwLXW`*;Wsru/BJ0(Rg3ax260c*QR9II33@MIrq/Cg3Ld=8.m<46jo73XvHsS/j.mBm7,%/tq$?Hsil-U-'dnTZ8<@ps0-XYRY@&=(6bdjpnR6x9x#0Gs*J*7X7?f#_.lKBH_o?_-bx-oCpITq8.#N=DK;,v9ggc=LV<i4iQXPg7+pkuoj3Js1+Gx.*$A6I:EbB<?iL$I^er/Lp$MQS$rQ#]:,%RXl7&u#d(3v5c#:n`((GX3(D6m^bsZRmX4fumqeC*LG6>pbd7;U<R.?/GiYO@=fh@TWu&-NS='U&g6pb`>[vaV<eI4k4p_c?>H781-tIkj>p_%0xj]q/$J4Ch(*5M9@;Es.aER@8MGvW$LkHL6:Zl<</m)O;#P(WN2n,ZnumSP+Ka0i,&:iX+ue#o=?;BsvVQNlR`UPZp61WY$Rtv)q6c76/5>iPJtI9@R;EL=1dI[j9*Udtm;#*nseaN*1n6Ev(:HsT$$-dnZvu$V#cQ0:QFf;v@&RZW+dgEwW/eabcE@Aqt9f,.p&Ip1VrZ6J/Cb$ToTE&A@jxljdtP6pDKLDsT.rBD^b?9MWs'wDDqS1lM=as9:Jt5lLq2iV&7Z9ua@d09R&gfx$;39SQGY3tJX2n',o)EUg?;%IINMDQmC<SqZSZbWM9l1H(WL7hf2[QYbK#0fNF_Uf/J+2j.SG_qCw7'Khcs;P8pWGq/?&BqQSm]5o.MK=gb=vH<kuc'b6(vP,xm)w^4<Vb:E4U<`J'icaxsk<xf<5EMN@61suf>9XbOaYIxP2BJ?[)0x0K<DI]xq(C4=TrKW[:@i/")).1)

theorem root_iso : renameOK orbitCode = true := by decide +kernel

def ceilingPack := fromPair (eval% toPair (poolPack ceilingData))
theorem ceiling_eq : poolPack ceilingData = ceilingPack := by decide +kernel

def refundPack := fromPair (eval% toPair (refund orbitCode ceilingData))
theorem refund_eq : refund orbitCode ceilingData = refundPack := by decide +kernel

end LeapsInBounds.Proofs.B314.Sample
