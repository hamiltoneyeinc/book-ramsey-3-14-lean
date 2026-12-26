module
public import LeapsInBounds.Proofs.B314.E9
import all LeapsInBounds.Proofs.B314.E9
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p10:Nat:=eval% number "H[k-=OugE[U.EN]*$,*J49.U9kI[0OT4GCTZs5hBLw$#l+'[*rq%aB6l?gJ);,f4EC`U/=ONcj8[RHY(d(N>__C0XD>c.og&4j#0wx@D+-KGUi<OixsLb3TNY9W4hb]r?f]2ixYDIBQ94=q)<MY-*JIC]#LO&f`^HNS9[kj<CV]ZHM<lEa7iA#b&.fQD:RG^FR9Y_G3hL2,2GAm;SlnGa)e^`WAFn,?^GQK$-?'4#.,rj#-@xwn/J^4+Zt6Di,3j<.`(&VHX4wsb]$8g;?GY,2,$4=CU.<Hp2x/w;<G#"
def s10:List Board:=eval% run 11 238 p10 s9
theorem c10:run 11 238 p10 s9=s10:=by decide +kernel
