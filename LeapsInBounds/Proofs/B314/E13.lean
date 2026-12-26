module
public import LeapsInBounds.Proofs.B314.E12
import all LeapsInBounds.Proofs.B314.E12
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p13:Nat:=eval% number "9]JY/1PM6h&#V[D7+&^W$f/pCsn+weW?sbb/vYYDAM3SrUvUH2x[o9dO6?'(&Tf@WYk*.o4befrU)N]3xumdf[MPAdPH>,JO[iwVnBx3tc`0TkR54HrwYWKb7H/>8A]o?)iv8r$iOO^iUS8BttFiO7mtW8tJ]3@m]8iKeA`fDb.JuTXrb-YwHK#?'fq[fQ8jJ,AKj`sSp59/d#B%At^i3MS.PBCeRERP.iZR+mIb;0Y08dr;Xw5Pu4?H'>6&Ei0+_4[Z&^D6GR5a-qShX]Lu@QIp?g#<R6;3v0w(#_e;L[(]7=)Uj16w4e"
def s13:List Board:=eval% run 11 249 p13 s12
theorem c13:run 11 249 p13 s12=s13:=by decide +kernel
