module
public import LeapsInBounds.Proofs.B314.E3
import all LeapsInBounds.Proofs.B314.E3
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p4:Nat:=eval% number "&>dKT)Kmvp)(fg(Gg7Yj)>tB-b[YfDAvUF2Wj=Xdw.T/pxJ9c?H[R(lFVlCQwRSQYZGkC&V+_4`*=UJw'FS`S5:bFXcP``D_;/G&Q8v`R@s9Z#c-6*_ZvHMc[nn'9n<LgsMs;AieB4+p#+W&*.n&L:M65,t(3E`xXxEpLAO;#)OL`I7[re<:N#VMl51m.>Uj4A(>p/@JOn"
def s4:List Board:=eval% run 11 162 p4 s3
theorem c4:run 11 162 p4 s3=s4:=by decide +kernel
