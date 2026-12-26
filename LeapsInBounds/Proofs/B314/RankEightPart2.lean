module
public import LeapsInBounds.Proofs.B314.RankEightPart1
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart1
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_1:Nat:=eval% number "%p0kwA7-a21&T9epX''x_G5qh3xNxJBY,*P00QcQ)ALWUF8RYG7cj&S.v,+qp?PWMscT#/lGv)bL<=BccV*&n&e[FV#[POORnC'1q`qTYEaXO;,3i>4@XlJG@kpx#>;&,#HT3hsqwh_dE%tYccY?waL;99_o4x]t@MCI]j+9F@>er@CoLE>SC/qmA.^0s(OUITxt/P8bs%fBE]"
def rest8_1:List Board:=eval% run 8 165 plan8_1 rest8_0
theorem check8_1:run 8 165 plan8_1 rest8_0=rest8_1:= by decide +kernel
