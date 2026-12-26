module
public import LeapsInBounds.Proofs.B314.E11
import all LeapsInBounds.Proofs.B314.E11
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p12:Nat:=eval% number ";IWOGgLUktEaUaBb0lp>TL)#:(=/iB1#Y@'r?qw9?EqYT:a`<Cw5Nf@+1tq,^3-_6.p2skh_#^WBr@%PYQN8<w]<^5,)wc^@vUB545Z1(hX6-_WFV7I;>'`jD1Z&;=h?nCclj@Q%0SZ=qUh@$kaC*Q.@j->Zw$eXdaeG9?q[/LZQ:oShHT1Ro35MJALDUW@$1dSVt4tLLr@qQ=>CH%>L:8m;iV_=AnYpY_b6Z5+6:"
def s12:List Board:=eval% run 11 187 p12 s11
theorem c12:run 11 187 p12 s11=s12:=by decide +kernel
