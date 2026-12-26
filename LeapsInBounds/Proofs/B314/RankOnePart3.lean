module
public import LeapsInBounds.Proofs.B314.RankOnePart2
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankOnePart2
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan1_2:Nat:=eval% number ")?ocmL]l-aPcH9Wv7Q,4)E-nZ%6p=&0$WnLWAD34D,R_CsI(qWSo+%N^75o;C0s/L_=D3B,:I#]fWBVT?WHuFnJK`UwwY3rQeV2i>A&fmUB='n6]fNk4;I4U9`cCksouj.BmpgbVHZ+x&^;S%$Nb4H>fu^cW-Tu<47kfsVv%6rnKWtwn;HB-4,0#1c:rI9E:.YCf#:b:Ibm>a'>Ia#PMls%Mv`7d&@#5%hkqR"
def rest1_2:List Board:=eval% run 1 184 plan1_2 rest1_1
theorem check1_2:run 1 184 plan1_2 rest1_1=rest1_2:= by decide +kernel
