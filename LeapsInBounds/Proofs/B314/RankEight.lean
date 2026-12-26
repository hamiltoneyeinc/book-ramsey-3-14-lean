module
public import LeapsInBounds.Proofs.B314.RankEightPart9
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart9
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_9:Nat:=eval% number "$dmPknRVC&$0TTQ06Jd7c/)plqBv*@1)^3,G*G-XW6AJua7Wx9(sV7rRc-8XVRTr?LKJMs0Kl1iXngKLAMYD2#BTam[AEq7wI%0K:8Vp_A+mV)-8Y-,I/R&c[gh(;4n^K.0FU0KA8^H8BLm.^JXo_fh)f@-+x^_,]8pJwc5f/5k;ru.TYkR&i2FYOnhALc:TPh'jJIRG#=p(X6OkeVA(<'QDcXK<_bWZ2)es3to=u>-,piUt/Vx54EkTLR*"
theorem check8_9:run 8 201 plan8_9 rest8_8=[]:= by decide +kernel
