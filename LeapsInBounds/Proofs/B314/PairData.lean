module
public import LeapsInBounds.Proofs.B314.RateData
import all LeapsInBounds.Proofs.B314.RateData
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.Extension
import all LeapsInBounds.Proofs.B314.ChartRows
import all LeapsInBounds.Proofs.B314.Charts
import all LeapsInBounds.Proofs.B314.Subtotals
import all LeapsInBounds.Proofs.B314.Flags
import all LeapsInBounds.Proofs.B314.Costs
import all LeapsInBounds.Proofs.B314.Root
import all LeapsInBounds.Proofs.B314.Prices
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Sample
open Finset Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

/- Compute four subtotals for each pair, one for each possible first mask.
Each equality below is proved separately for the four indices. -/
abbrev Groups := List (ℤ × ℕ)
def groupAt (a:Groups) (i:ℕ) := fromPair (a[i]?.getD (0,0))
def groupSum (a:Groups) := parts (groupAt a 0) (groupAt a 1) (groupAt a 2) (groupAt a 3)

theorem sum_eq {f:ℕ→Packet} {a:Groups} (p:∀ i, i<2 → f i=groupAt a i)
    (q:∀ i, 2≤ i → i<4 → f i=groupAt a i) : combine f 4=groupSum a :=
  split4 (p 0 (by decide)) (p 1 (by decide)) (q 2 (by decide) (by decide)) (q 3 (by decide) (by decide))

def trianglePacket (r:Rates) := triplePack 3 Re4 Re5 (Re3[5]?.getD []) r.t

theorem triangle_ok {A:M} {S:Finset V} (h:Avoid A) (r:Rates) {p:Packet}
    (e:trianglePacket r=p) : Bounded (F A S 6 R6) p (-bill3 A S r) := by
  rw [←e]
  exact face_packet h Rstage3 Rstage4 Rstage5 (i:=5) (by decide)
    (by funext j k; fin_cases j <;> fin_cases k <;> rfl) r

def BridgeUQ0list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "G:o/_DSnJh1^2+Xk(V6V,J9MX&w%VNuG7q.-4+]mmmd/exm(3H43E*)%8%:JlV[;O%X[1w7SZ.J3[K#-H:$:pt/biB<>-:heMlJOq[l'S?JG$,f%l?Egf2Qi=8^NKK5%L")).1
def BridgeUQ0fn := fourthGroup 2 Ue3 Ue4 Ue5 (Ue2[0]?.getD []) (pairTerms 32 2 BridgeUQ0list)
def BridgeUQ0vals : Groups := eval% (List.range 4).map fun i => toPair (BridgeUQ0fn i)

def BridgeUQ1list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "*-GcJJ0G7bmYaLI)o.@gw-)U$pr_(LmNF./)#h")).1
def BridgeUQ1fn := fourthGroup 2 Ue3 Ue4 Ue5 (Ue2[1]?.getD []) (pairTerms 32 2 BridgeUQ1list)
def BridgeUQ1vals : Groups := eval% (List.range 4).map fun i => toPair (BridgeUQ1fn i)

def Bridge9Q0list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "/r=hW@E>;SETU=h+Dg?</aP2cq)P^XY((K<,89YFcBpiFK(Ys'OT]oI<<n=%s$=Q()Tl$;ZEM)3_ccp<;%[bNMowlW/3]rY:>=FAnm1NFB5:oSxmtG@,S@4-Wpo/$nV)pkBEK)MOJ4Lu=/7-wENRGgCX^p6sPWJ_k.]V`6wT4`ebEHw)X8`(:A(QAccw$nuE6+Sv^f)Kt?0OEbXH*ZYKH#9Z&Re-m&%G0=fpUFGhav0=Vkrn'uP.LrJ#h_(=w0wSY3&+:1h2'`^+$33'W0XjXbYQ71Yh:J2CZuP6['T6/aKW_Q7hb:'ZxD]`djZRD]LfTuO]>HJ7CkmMX]+nw=x:l-;Lxu&Si;WjI*et]M^:1DkTK'&X<x9P:NI]ImD:#i=V99Ur&AIB+Ns;1cHc+XwGdfsPd]UlR.?$N/4..%2pFn%deUA9WY_:9TP.Jgv:dOVL<1UFNfoD9LqMN=t*c37v9Bi'*9JKt<g((:NJrco]T%,wJvpCba9S%N*,LVLXV7'pK]t+Zi4O")).1
def Bridge9Q0fn := fourthGroup 2 Re3 Re4 Re5 (Re2[0]?.getD []) (extension2 0 rate9 Bridge9Q0list)
def Bridge9Q0vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge9Q0fn i)

def Bridge9Q1list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "%2PeDJ'ML3?x5.`srd(#4qBb0#YwIF7+w4Y8u-.RD25AKpWl*$kl^7d23kC#qc6`Nf?u/Cw&xk8IYo0.&M5sp6ZkNc44<Ynw(J`H&(?Coh_t6`b^eBtYtJ)I[3%_:;;PuSg+BqrAD=#OBi'=b/vdIi6qIPQNZ718[6-X5ltXUjq8fCBV:rvvAunl'nw;EA7SQQ4`8@2@QMc,o(Dv[Bv(/32>meGeVW+R-/x`Jta2/msZq;3HhwDB5Km(x?xHEw0@3B#PhG,iKPb`j=rJ&t_t<?>^Agd%4%Meb&UQZo;eq(A@G&Rou&N:^l^,]`E>ZJw^s40F,7x$%ZC0dHoCIuu]l1U9adIVVw>ibPXV`O3(#QV7ZoO0:@Ok:*_E2fR)F5_PNiuA]MU(?<2JqTWV4sRTE`*V`]SC-l<PvpiKR8ftm")).1
def Bridge9Q1fn := fourthGroup 2 Re3 Re4 Re5 (Re2[1]?.getD []) (extension2 1 rate9 Bridge9Q1list)
def Bridge9Q1vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge9Q1fn i)
def Bridge9T := fromPair (eval% toPair (trianglePacket rate9))

def Bridge10Q0list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "tB&:q@[l%CY9s[/ZbF)J[Ym/br2Idf6SmEnNMwuw._dG3t`;nRU,N0Y;J'.CIiwJSmwWAlnp_C$v38*B?*:k.`a2=J8@%5/O:8@NpnDJt:*jwr')?Ek$dD)87l=l&5SCpYd@a8q,shw,ujV/Xrox^VdeNBI^a<7FTe@$1MtJ[^*:im_P_9$Zh->8Hu/?4_wC?NYO`>p5@5Q965Y?qGD=Dn1Zl*d8r9Dqt].ovghv_Su&oN1T@V4&?JPOf<K@S>&>%ADl&A@GDA$[dbsJkD03sm<IN^lw=)?Dc[g7we%n]W;C9VST2(SoWc`:dBlC]H(XQMUQVSXU.h26pr$0#9>@8E62^(<6q@5:4HYR1AB#OTdlN-.F1xW)JR<a0uADrAKg[.vvkn;]n6Lx@X'he6bU'U1ilH[<>a%[+><I08_>A^[#J3D:YT^PsTo1sQbTqFuTt%3KVE3cNM2UeSbHZKa")).1
def Bridge10Q0fn := fourthGroup 2 Re3 Re4 Re5 (Re2[0]?.getD []) (extension2 0 rate10 Bridge10Q0list)
def Bridge10Q0vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge10Q0fn i)

def Bridge10Q1list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "X%NQ&X%.TC&Ls(t4jnF-&gL6^<2q..h:_Yg_'C`LocuPCRW0Sj=pQQno[r9Q5<J*7D@[/RYD_M?^1iVD<EL71U'Wg>KJ]$2wXc[H=/FP(5R_DZ9fPdJc'i)FXCp)(llU:m9q4+$0-bR$nI?L,X?vh6sPjv<Cnjj0n/YcskK,vKY9<(w<@/9/)7e5%4Q<OKw)j%?_BL&Idw_3/87Hr?:p)iNHKmrNxG0L5)Xl9TR-@ktv#vipr#ree1*f4faf3])pF[G]V7(3-v@6`v:tAA6:>M%5@N_x>aZAkvRO[r?F0[T*k6-kdKun:o_G`4pB2hF5^s/<tt@d[Zuo5Y2KRts%L8P5CE#Z4/6.srB7Q*d<>L60d?NFQ5<aHTW=p*0AsD1m<5U9?ZJ?6RmR-k50`(.P7rfDTiA.7@['X`$aVV5j7XU4)Z<lt8xmSRTAbDE58c)I23.EFPwf06v?*d&?4vtVmf")).1
def Bridge10Q1fn := fourthGroup 2 Re3 Re4 Re5 (Re2[1]?.getD []) (extension2 1 rate10 Bridge10Q1list)
def Bridge10Q1vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge10Q1fn i)
def Bridge10T := fromPair (eval% toPair (trianglePacket rate10))

def Bridge11Q0list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number ",oXZ2a)ZJF'QPr^ogaVKglQR$>hJ-(mp#-KreNAV*u4VJ+glp&Ts9U$`@i.ma3,8Vr@6+3cT`48^HbE3;@<4>6q_K/71js<^a:k98xRsXF$Uj?j4*Y&4CFuIYTUAexc9H%3W]Nmi81rb3=bx#1g'pRJ.T>A6U-#+E9(:lcB9#'s-#,+0/Q`7j&A4L9<6:0DY-;X&)J'e_5tuXY9KB2(PL?wvvkE`m5^ikSP]G@1PaZ#r&*,CZUhvs>TWE<Sk]@po7UJ3lL;HKZ=xwJmm;H9sUk[Kwq_0/JG=rJcluq(n<?XY(YF$2qvKMOLE,u0x>UfJs55+FB5Vad@=+_^P&_UxxN:TTk-7Ok*XD]a-V*n'Yt$I:S'3fow?Uw%F,J:d0T5#>ts,Cf)Jm2NfsTtEr3Y0.+49#JjWSbee,?sNL`)WfIRP>G;UZ]FUo4e8[SA^'o.4`G>]);/b$DxN#>&f9q#Kdo,;EVS7JY@JBbo7HHj,*RL49QQ-=@@h<&uK7$UH@7VM7nY?")).1
def Bridge11Q0fn := fourthGroup 2 Re3 Re4 Re5 (Re2[0]?.getD []) (extension2 0 rate11 Bridge11Q0list)
def Bridge11Q0vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge11Q0fn i)

def Bridge11Q1list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "$;Ov`2?62mE-E.BUbw3)7uRwI[b1VBnTrLJ^Lpl/%7?KQvD;%.Y#%s'#RoHZcssOr$6^VEP%W>`12fp4Ee,]=`K&IK:AvC012))r?vd$K)kfljrkcCETWGk>/xS#_DsdEU+2.&`$F9Fa?:p/uc(p<eF6N#F.Mj[hh7a%:$X@rhpj0rTv->jI=NVFNFfKe7jPbfp5Cxi*m.0KlAxIx+4gLgof<N7_Hn%-I-^*b;[s,oPJeb,eJ/Jw%6i,DqEjEi-h?CHq$N,C.:FEdpWEij(>]6(e(]CMgo33+(w:,.awIW.-F4t/+Qn$*n0qn8W7XQ>Wq85bUdEFw@bs4-4#Nu88`AYm,9S/2n.`m.V'M7MRBfh:ULwRJ<8_3f5?>lhmp,(u0>p1vPZxc%ujquKo6%;DhhmrX`()I0*iWA=XbxtZ")).1
def Bridge11Q1fn := fourthGroup 2 Re3 Re4 Re5 (Re2[1]?.getD []) (extension2 1 rate11 Bridge11Q1list)
def Bridge11Q1vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge11Q1fn i)
def Bridge11T := fromPair (eval% toPair (trianglePacket rate11))

def Bridge12Q0list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "'`X>B6Qc9,nvaT<rMKA6Z:^lFEFq24-rlqVQxde*1oML6&=R%AqPQ68NK?/58Vbn3V4M,&3>w+?/8S)duhk%fpPS[cMUHuP[-$)U>nCR:ST>xfC;?8(G`BF/Ls2)c3>UjlqGp13>]6cHx90:1KtPcmI+NZgB2W,A$8%VA%4G,ItZb5<RRNp'Q^jH<i=th*g<-Rcfed4Le#].>G4Io^.b7^TB1NtHe(qE9lv)2s@Uv^SoB.Lr:8KlDGu>se6SnqspaSKm(cQ,-,q2J&l[SDfJ_VMQh7atSb;SM/joxQ<'5:qF`0q(2x7B54wh-4>@e/63(@@V'0X2ObEC,e>/di]rb_3xB5o;`:0#K57h&WO%PH*.an,ImKk_g]LQK^S<-sUO'%'w^oB:%efXv/<O5%*w3r2hV;Y7PqY)@uLid<>Wc)2ma=:xXcMjk7?k.ggR5E+H4saoW>ulf5<3q*SHZ/++B7aWM'm&$ij6t_7T'xuv.pr]MQS6:35pUOc^+e9>fU3hGdfoUT2FS7]i;jd2daSeC7sE)axG6i,=29bDwsI0cTZk#mJv>&[W=<jQ'fu#TPf+sT5`NkTeIFx9GE<o&F.QO)l'j@H;4B%Hr5>Ug59lb_sM,GY`fU;gicCto<wR,I1Ljm9eF(FYxmaN9A1i7<71fO+xipv`41.gE4N+'CDws&gJh`.+=Y.@W'6Tn`H,5K,M6")).1
def Bridge12Q0fn := fourthGroup 2 Re3 Re4 Re5 (Re2[0]?.getD []) (extension2 0 rate12 Bridge12Q0list)
def Bridge12Q0vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge12Q0fn i)

def Bridge12Q1list : List (ℕ×ℕ) := eval% ((vectors 11 32).run (number "(,h:%b'3''B$oOGDehLZ5$%[mLcv8=6nB9Il'QkTnIqkxujIA9ePibKF9Mu(J)2fQqOQkJR9vV*h(BdmdMhd0.%w(C_B%HFTvmEPGB0Z?iePPkGYux;Pv7PF+>J/BNC]>=r:nh@x+c%k<hxE-(jY.?eL[b#cLv/ifa;>bKeo9Fuv'i=.rDfIY7aV;xkvqw'3eD.8_`Rc3$75BlUbLubVZkSlMtQ`>D=f'(h/[>;N'r9Z$sm>@)38`'tueJ5-Q3U[<Mw#nV=,tU9i>kmqHv+W_YGo[C*Zt'R&-GGD'O7.BKheJp,v;QTF'.jfO4=CdXV:Z>jPmUSxeoU;,j)O:`^kh[s29rIM(Uu#tRhgBNkX3)N%S?8n#1XvuMd-AKVLjk%E5vS,;]q4(*R_k7imawuEtGhT]>s+rLWX$JE(X@&Yd2tO9'vhXKS_@M_&f%4pPd]5i8W,J`@$sVR&p6^Gj^0lW^;'.;b%DH1V4uSx9TWrEn-NoA5cX;jx,LB2/gx9gs1W44nZpbHKks5(5BEP'#_ut21jA/V:RtI%$SUn(7CX6]bGA+E%3q-$]X40<rB<DFocCo,V=cW$E(#%iYHE-EB?'#'r:T^_qAK`0$9VNB']i@FDsR&^Il4ggDO#`@XO%2VT`9e1/W$1He(YGY_WQV3NLWn9+r2aTx<2ve2NVgVSn-cO(#hIW.H)f_T*/Kh.S&[b^fWDf")).1
def Bridge12Q1fn := fourthGroup 2 Re3 Re4 Re5 (Re2[1]?.getD []) (extension2 1 rate12 Bridge12Q1list)
def Bridge12Q1vals : Groups := eval% (List.range 4).map fun i => toPair (Bridge12Q1fn i)
def Bridge12T := fromPair (eval% toPair (trianglePacket rate12))
