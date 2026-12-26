module
public import LeapsInBounds.Proofs.B314.RankEightPart3
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart3
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_3:Nat:=eval% number "&^D+KPPt%mlF$#=,37*g.woYmtl5.@o(d#97Q%T4F&_eV8L<R-N)h<CDo5n[OD=A*bE.usqIf[hb<c.&-p2GoPuKnK*5i%ZI,fmQln0Jho:v`27?/O`LH5IQFiD*d`Pw-rP,,^'rg)ph[5$T5V[x-BJr6?W?Sk.'&ERO1]'4'LvC5D8n.#-Ggx-)1fPtTkw%YwTI03cR/w$QIm*ewgH=oSAhQQ_cj`1k5lv3@DsGv2+a3))nRj6X;;?N"
def rest8_3:List Board:=eval% run 8 199 plan8_3 rest8_2
theorem check8_3:run 8 199 plan8_3 rest8_2=rest8_3:= by decide +kernel
