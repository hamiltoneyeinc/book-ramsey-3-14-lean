module
public import LeapsInBounds.Proofs.B314.RankEightPart4
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart4
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_4:Nat:=eval% number "(w/^kZkMnQ)u/uh9c_xFO:9rPY(Ln$X)S;XVc6'A;Z$4_JZ2EeXKqo#83pu^9%b^KE._lv=)sq+MxVuT<cod.mrB.$`A('Ika+Q/-7v6fUxlSM#_dLKG@[Of?q_lcd02.4J,-b;pCP8,P/#:aq[TFk7R,.kp?*qu8=G]O1v$c1L&QUibEEaQs(mjes727%x&@Xke8c`4Z<>4vTwmG=a0%m`hr3lpYqMfHbnk%S$8)3fAT,&l"
def rest8_4:List Board:=eval% run 8 192 plan8_4 rest8_3
theorem check8_4:run 8 192 plan8_4 rest8_3=rest8_4:= by decide +kernel
