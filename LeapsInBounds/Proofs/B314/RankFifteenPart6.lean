module
public import LeapsInBounds.Proofs.B314.RankFifteenPart5
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart5
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_5:Nat:=eval% number "%X]aKm^GC+.]pI^B[6%/8.KpE%sSO^7%i;c18Ho_49=hGa(NCfA,AY#GTOesFd0sBhUCvw>3X#chpUX^1.2TPaK(I3k33cTYtSVLSx:@q(ix^_,%wi-J&395Adh`@<8m&+7;69)DCoBQ.Mfc+6u=SZ_?%r_xo4H;PvUJl_%VX@v@$UV5X&WAa^v@QKsgWd40->:^QgBYUDq]&HQ4H;b3[g?"
def rest15_5:List Board:=eval% run 15 172 plan15_5 rest15_4
theorem check15_5:run 15 172 plan15_5 rest15_4=rest15_5:= by decide +kernel
