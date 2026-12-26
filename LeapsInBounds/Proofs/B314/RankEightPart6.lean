module
public import LeapsInBounds.Proofs.B314.RankEightPart5
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart5
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_5:Nat:=eval% number "%LO):lFCeUk*^,Ff9,;?pWZZv*5;N^B&$6r+co?R'%P6oEo/lL-L7m<9llDe6d06g%s8UMN.Qud/#Gkm4I,9La;Y`'-:vvo?87CdaCO3q5tv6N=aSlZ<5(?311&t[bf)#(j=Ivjk&5g_+)jePHN6m$xrjR%6rJB.F@jeK%d>EljjU3,cqDghj6f8"
def rest8_5:List Board:=eval% run 8 147 plan8_5 rest8_4
theorem check8_5:run 8 147 plan8_5 rest8_4=rest8_5:= by decide +kernel
