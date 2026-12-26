module
public import LeapsInBounds.Proofs.B314.E4
import all LeapsInBounds.Proofs.B314.E4
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p5:Nat:=eval% number "2UW9g>ei>Ns>@'pxs*djpWhV>dwp#c(iewj;:v'[T#d61kG(E&K*9wkCKXcG#@tVctSL@6)*X,eHq.ge[m5gO+llVk&h>P'44sFT8OemTft2G7<$@h0&l8/10JodFRxdb^Wr7H33]R3Y7%@;J63r+d(9PikBTwJHrZaJ)M:#B_L#(5@VQ[KnHse@S.eGp`ORkY8`XD)jS+,uiK<&.E#679'oiQFu;L&V%V;Q9cTo]'rd"
def s5:List Board:=eval% run 11 190 p5 s4
theorem c5:run 11 190 p5 s4=s5:=by decide +kernel
