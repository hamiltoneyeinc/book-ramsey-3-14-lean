module
public import LeapsInBounds.Proofs.B314.RankEightPart6
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart6
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_6:Nat:=eval% number "0@Y$nUT9Vcf`ZWGN`Z%-`m/9hHs.&bH@Hl1+_W*U(D;`;;9f:Mn(e'f^Mk`u7u`k*?5Xl.-c3q?>[;T5m.K@AO+&<j^`nFa:cuSv@1X&j`R?39c/<fVc.FSsr%uKjLtFw,P:/4/tHmAAY.9+(`wkR8VDVe24^dZ^<9$ADxa#6]l`rUbaGg+kZ$J]EG&J3CwBgjn'(+Fa+YuY[6B7m@E`aJ0PlUBe%$?i_(Pi#*rI;807(ColTqqk;,$#)cC^=4cr^Q:/p?x#0CP9s6sC>B.j#L&eM2Yuh"
def rest8_6:List Board:=eval% run 8 229 plan8_6 rest8_5
theorem check8_6:run 8 229 plan8_6 rest8_5=rest8_6:= by decide +kernel
