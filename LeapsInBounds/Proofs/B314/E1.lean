module
public import LeapsInBounds.Proofs.B314.E0
import all LeapsInBounds.Proofs.B314.E0
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p1:Nat:=eval% number "6x2m$C'L5]wr^G31dUQu<)C>a],Q/?2@)S#wL[;$]JJ'2^HfmONI3>1/=Tg@r8H=jr?/paf9&7R<D(8_56dLglf%WL$'GLcLfBiC$OT2)Nncx1Zk5k&NL39#F_d(:`Qk8`X`6l;I=Z)Rd#`4ni#c'drp(7a?5SB(*Ti/9$O%#_jBv<N7OEulV48dja<YlirkulU=Q3<%%Lle:]1k*1aS^-cUBDvQ8'u77a]0qxBB1Kou(AUxm^M`(F'-KbC;UJ5r11)OQ4:vN%dx9/.X84``bu-)V.RW)wvbO4w.8.*v=iCD]:tJbWv>(3ZQVm1hlM(5oG];'1Zl>JuM.%0jl:V$tO5?'a4mj<VlE$]SeATMV9=,fS;&OkV&UK;)L"
def s1:List Board:=eval% run 11 302 p1 s0
theorem c1:run 11 302 p1 s0=s1:=by decide +kernel
