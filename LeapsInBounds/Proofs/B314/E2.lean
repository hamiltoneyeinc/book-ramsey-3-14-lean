module
public import LeapsInBounds.Proofs.B314.E1
import all LeapsInBounds.Proofs.B314.E1
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p2:Nat:=eval% number "$67PR[]1v%]CYH>[mY&JvoDq#F]/^en0]3F2'%+0Ot:A2Eo22.4g4I#5#XOb`]+;.exT)SS_ER)a-QA7D>A4@^2frUdae3fP,FA(E>lInPL.rmF7M,ZNm'<p.a0lj_2F8RJ'hOgaal#UNeu'>57t$xC>&dY2kr?e/;#Puk0bX'iYgUgV'/<?0,3&hoqmv$-0`a4:?aB3Zu(T]KdAjKtOj7[KT/Sq)<1iI6KC#tbo``mR>JNU+PNf@XlqYbG`xI^,VXp&Q3:We2w<cf0[hCpZ.;#eDu`LE7*F+*Si,1._J^PQ[hR."
def s2:List Board:=eval% run 11 243 p2 s1
theorem c2:run 11 243 p2 s1=s2:=by decide +kernel
