module
public import LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p0:Nat:=eval% number ".3e-lG]lI7nX^6%i^uv+2xC-S_7KIcdZbOP9'ul_pstre*2oGf1O=ug7oY90`__hVA46[RH.3[-NEIa.^0XeK_xAJds3Pe-M:nx+aPSSF6:]GR-d)g=N_89>XgHf>.4$FSYPpMJJ4>J<Q1si%f#EY+[M74&rkZ]GlTMAk%'u@v-YX7n>`[8U']pc&on+g@R+k?2i#hH^[J4+tCB[niW.$Xha0.wCbTXD@klG[^F*W4r]Y,e,_dWX7&ZSO"
def s0:List Board:=eval% run 11 200 p0 [seed 11]
theorem c0:run 11 200 p0 [seed 11]=s0:=by decide +kernel
