module
public import LeapsInBounds.Proofs.B314.RankFifteenPart2
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart2
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_2:Nat:=eval% number "%jkI%`=4kZG6:Pq.EYvHhQZG^WQtsL%uZueb-q2^/GfBE?)V&2[01%VMgoiQQC;X5AFBl1AsDW7e2l3)Mk3BA2?Ik;DJ8K@9E1tI[`S6@kcko.sA6dk-w2PJ(-XUc@RJCbJT?L,`RKH63XDp_5uZG7Isp]Me@tiiN]ka-B)GB$5:PT-0;4%b/PI%w%p:,1[N*IEp<ma;WprT4pEk7O09?3Bqmkpao-2BkL3I6p=W@ulpprZgn_"
def rest15_2:List Board:=eval% run 15 194 plan15_2 rest15_1
theorem check15_2:run 15 194 plan15_2 rest15_1=rest15_2:= by decide +kernel
