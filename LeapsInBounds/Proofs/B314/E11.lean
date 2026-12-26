module
public import LeapsInBounds.Proofs.B314.E10
import all LeapsInBounds.Proofs.B314.E10
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p11:Nat:=eval% number "-Rl98u9xoJ?&:ExqSkcJiI3LTiV)tm++/iT2xM(t+i7C#27b`1&&D2GBG.f'1?_f9=8f`gq71?1Kf&*?,>ic6<I(eo5QsJFK?:Rx%oSHW'7[j%JGpb?oEDs.FAme&ag%[><]sjdZ[?%T#+xmRAO?(D>UK#qeW'G;qZZ8h6qdDnA'j:H%Ceu-QTBYZ.2C+Rg,xVi$iT8rAvKijh;kq@5@+AW9Gh0H7c1Qdn,9?I>_Qpo2>(n7tr1H^[d9+L'L'6@fN+1Z'K(VErW`Ax3+c<v.+"
def s11:List Board:=eval% run 11 222 p11 s10
theorem c11:run 11 222 p11 s10=s11:=by decide +kernel
