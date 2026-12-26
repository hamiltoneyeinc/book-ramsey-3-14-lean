module

public import LeapsInBounds.Proofs.B314.Extension

import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.ChartRows
import all LeapsInBounds.Proofs.B314.Extension
@[expose] public section

namespace LeapsInBounds.Proofs.B314.Sample
open Finset Base
open Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

def key4:ℕ:=eval% number "$EqJ+Km5$'TITfLx=?QjLUFT#-La#Kn/'BXX^+;3T2DP`Bi:IkQD#akDXeL8(](R:5U(bEBA0(:CtT)dgg1L;1=V]p:Sv;AwiaCxtf5&XhXaiN%[v0c]c00`BjnW[n)</6//YvZ*X;NVFgNxw)BqawW/Yk+?(gn>'7`F2P[VqaLsNd%vg$$oU%dS^_$Z'vG4?)/9O,efZuQ/0fs<j@/(;[vO&`VEYVl%DkE#6HW*obpe:Pi(`I$1/>BoDCNm7KejjASm'oOGa&`UsV%j0>lUcppPuqLoh@muuHade,]a`9QXt7^(7Sb?37i?KJU1'wS#"
def key3:ℕ:=eval% number "W:Pi,0w(U=>J]rfdpve1V[Z^vp$+Hi:lm)W`#:IE$)XBuU]?486m6h90)OviEru1t_-U/o],A_9Gl>OF2<IiYTB+<?Lai-5]bS/)u[?4;L1>IBY9J#NmjDV;l>&9%n_BL#9iE?3G7s:7n^U01+mO6f/.4c.L7jfaD<#Tw(aP[$jN.CtPcpqL8KAMuoKwDp`Ve]h?(o(]_REgHB-hCFjpeak>Du(SShP?OhcvZT@utV+Qf#MkSxc%+nH+fkllTP9OVc4Ih;DkPx>$Yf2^;*q)I53x),dsRcfiwX-@-t>LGvOMM08r5jQw@X84BdYcx*BUmBY`FQ<7%*)&O?Ge<i8XP4X^i'_WXGf&W4vOP2D-tvLrDE.+CFUmeWocNMf/UWJm;n._F=+XxNG3H'pVwcUfrJduTe7is)U.(v83K$@QW55WI?N+C$A<p,q=WTrGm(g(s&LOE[6Fuxd6hJaqu];Qt)iAE%YQ*jC?r%Qn7$_TfE87lp15NawJB4.5JY<;]3A;[H+g#Fq[Z$i1+>9<Lwm7jI[I[?dc,dvDUfwi+EP?A;>*-oHRJh9#Q#tM3+o3gSJm'ZeTbCf<)68'_9PiE)5W3=:uuYM?rq#;;C*)9knh6C*>M@u&TA7-R&ga]UL*q>G"

def rate9:Rates:=⟨key4,key3,(eval% ((coefficients 35 5).run (number "%PRA&n.e+MTkZC7DZ[VI9;9'fOCH.oWW;enJM#bH/e/BC;:YJHZWs73u)f_)cHnerL1v`Ov0$e/djc4..N7#S^uPJ)G9pg,u_+f.d$jmVr_G91gEk88TNeSU._x745ev)J>99BN0-,7.uD1CwGR/7kAm&u.p[UVBklr>@3hHX-,[M,_(?/n1t9(Q;>W?DI5VNx+RTD@xBPvma%pkFEvc:$f0CRam8/Bfq=V(K_k1EusMp0JP-K8QXJw3$kYiDXBH$Q(fN+E7dfYlVG4K9-6v4sXR,.EgSZeQaYW]9pckEd>5dpiOAk17")).1),
  (eval% ((coefficients 35 2).run (number "%'0t$Ylv%`5]7Fn>?1utc7Y.>%:01/^17N]a0:(P@GSF35)68u3nZ&;S7tpVId]n_=D;Bt)]i3+kuGDEw%&1Sm=V%;-4Fk=;P`@25:HID,B]%+lE[UhcIx,215r;?*N<Djjk*0<t<fN0>fWFY>P*ih6Qp.5tgEUKaU%d^1E+pfENF?gwepjssW&]+F?B@+K.N7ggO830+T_;=ftGqng_>-%nWvjA0.][8")).1),
  (eval% ((coefficients 120 52).run (number "N_jBvIC;>.=]`5G5Ggi,ZhGu#]-`8><,2$iBBH.=UjVjuNFFU1_:kPJ[G+H'qa5`QL#UK/jKl:<Tj3Ug]7bAMgm>+HW3r[E4cD?QLgY)h@6'vg3Ouo+60v.8@dwZTo?Cxa?UDwY)PU27lGvY@5c*8Kc]ZOUo%fDlq;kr]d_A'*.,6F1DJns&h34i.I6K48d53QV'[jSTd7E6ot(h8QQJBgrQ6+r+8=6Q=c9B<v0>/n.Nq;.l>9%e`?b(,%%UX:1UrEFjtA)(1U#*G(gr-o;:vP40Co]PQmEE[&4R76O4K0N7F(@sAx")).1)⟩

def rate10:Rates:=⟨key4,key3,(eval% ((coefficients 35 5).run (number "2T'.FIC*_Y=b$gu_tkvCKjJ#,j?/5%.RFp$7`JxND-?F>dOD6,D)k1@%2:.6Vj.)#j1_T]Y5iPN*483DU.QM';Ww8j#1'tuJ`Y@TmY4Eo:M&GaV'4c=d]JTHZt%4_6aAoSifvv::60]<9[DN=OLY9%c',hUvYNXkhlTd2/WwDcjPo&>3lsMw<$`01O:1)[J[db+a%Mp#RTE0Q*pTrJ)rPSEQ5nI/3uuX`omw?V(hJPqG_<L5$uq_?%pnLd[dJived`(3OGRuNd;cNrlIw'TC2ZPRB)xCcA)Xumg*^aUGT*QP+ug58%euv/")).1),
  (eval% ((coefficients 35 2).run (number "bg#1U5s[pUl#;T`@A%u#Vc-#`F'feaqw?J4(`0F[kk)KunBA[V^Z#`n42HdN)?S^<cj><6'0)u58'JZ-]45Os&FM;(*cS&sXYSs.vR>44Ur7nt[4+U<hfX$qs]oO7NL*L0hsY_mBNB,UN/*Ccr2pW*6Bw:R9sw6M2O/jY5dWnjBjiJO5FHTg*U3pJ?e3=#K7,&LjELvriBAjCHia")).1),
  (eval% ((coefficients 120 52).run (number "'9.U/op9bZ*;MW]2#`d(Xa/^u=)1heF>n;u4+jDjk2f8.I.Js#a5?'-9VSCYHbx)J'H^j_NZjf)PndmTWKSq3mR1kMKF/X#imtgpA;ntHJ_DLZQ9w9[$5cUaocPEke4&oO4`^Q`xT1[*&1F0LFH3&)lgHFNJ4J^^;kh=Tn1S@;7QiYJ<ZYPdl6Dk.`>ssv]u+B,CWNYt9$@HiKMq'/1IRVp/')]YSxv=v&/?uJ=W>HV4l#B4v8Bc).xL@a]#=Q1QACGA%(IwwZ3dMXw1dsWxUFDO4%7c7(u/B,9]GNENvMo0D='VO[f*&tD':a&[1cK9T=0s$W`$w*FcnHOBr8+aq0nK")).1)⟩

def rate11:Rates:=⟨key4,key3,(eval% ((coefficients 35 5).run (number "$K<A/;l7ImrpxM(-^[D)D]v'ikXS?g(rdM3doP/EN#%42d.8/R)w>5(>CtelTdFvFV2<0bK#[Z%]$>C`$sn3^NF0#<-HtfH,7C;?5jB9w`?wsY`h$[k9xo5b,$8gaEjNS]LjWNbOi]n;R&WkBwK^7D%Mcp;LJsdioWve*FV4H/RWOMDR>am],<,@([FRtB<i:gNCx1JNBdBY32k[n]vQTPu%/[&2@Bof)5fK);P=jlHCl[@e$mKku,CWInLJ5eiY(9)")).1),
  (eval% ((coefficients 35 2).run (number "+)+)xvf8dJo;`U'cS.-=3>vGK&;e$xsLMY>5t:o8c1`'[:1&WvCoe4gJ<H93IcMLcS0Al&`/+kgQK*RC_gZ:;<vAGY'vtlV13lMJ#i(97S;-pp`Zv6V.`&/:v%C2E;11B8B:k+q/&UZ-]7'C6iX841<UDu&Ysv`pM;hRQ=r1dV7PAQx]Na4$&P&3%j#-3H7$K6H@^S%60HpP8$P8%L8(i")).1),
  (eval% ((coefficients 120 52).run (number "&LD<oB$RNEoV0^jYf`.xA2/C5,ZQ0v7j$b9T5g+&e0IS2Ws(rn9oS(]sxi<+r'i.cLi3E@DC8e>X-oEoiQhG(Jnx=:AJkqnV72@gHcir>Wlf%CHTH]ijX)e-FJ>XDXJA(nnvKO^NS*A[KDx+qo:=s67'._p$-:GGX@c5#9e2h8'h3fH*Is7fkfD?P1`u:D6`qrSpQkoo<oB5A=;0J/AC3KM66LAPo,)_Vwqeu-',_3ORXfPX3b^/LO)(rGWSu-9g*%wh<g2uI.;@A5Zr$7oxek<qP&YA$A4xkLXBt#JS6n7J/nKx.a4A_wE]H+_Y4KQ-V:FD)X)>]_07t>Q&6gqcWfdMq-id).^<R")).1)⟩

def rate12:Rates:=⟨key4,key3,(eval% ((coefficients 35 5).run (number "_j0,?:'O0frwJxjvT[]-4>oL]L(d_+OVH4uMAh6:f.^=ZmQnK).kBOmh*0D7/0d?SnU)jv[mN/#p^l-KL'9m)+$U=.1C&;,0XHo)gN=9#AJ+tiNF@(YA<o71BX;,r?$7(heZ</Dt$r^$+3b`n?,.-L*0.ijjKZDa=B>iYH2c:d#%eo72:x0048F*O$`'ExS;ceDjM@)5T^*6dvxea,lLtR*v61$mWe")).1),
  (eval% ((coefficients 35 2).run (number "%r)=U(N8[m6Crp^;2;,ah*Rjvk5.5JxRP5#QAeg;MGC*Aj>>4,X:t$g]?ZPt]#Ru$W(U#AonL#FKvcM-sAYr0s6XV@2g&?^ql:ri'U)'L=Wj+WObuQ`%)H$n")).1),
  (eval% ((coefficients 120 52).run (number "rGx9'9b6TXWX9Verf4^G<`f)5T(j</*vvJEUblYk]b9Pmsw=&tXtJ>5`)rDonl`2PNfAZk,[3NMu5Ha3`mu(C%RI&Z?8?4>[M:@[AXdO.#3`u]*o-bo0prY-HmUSXh)VD/8>#[>i_iv6G9P?=6dT5D'VgjIDH;1'CxIZmw)*TXZw&6(mCh((ESO;h2-J`Hn?9V/PQuqp3p?ss+I^NvWa#H_JoG%#2.u1</E'%K+/e/n16cpB>Tc)-8O19-aHO'BAZPfJ^*_leL..bqSdp&U2D0DTUJT.[w`n;2x[?Ke$Blw9?H&icvk9`GfVd.<E1A)8MKZ+,ZRu#n0B.5*JEaO`,2IZ$q1KXX,%kEinb1(<E1(4OMmMO6oNv?`uQYPF")).1)⟩

def rates:Family:= fun a =>
  if a=9 then rate9 else if a=10 then rate10 else if a=11 then rate11 else rate12
