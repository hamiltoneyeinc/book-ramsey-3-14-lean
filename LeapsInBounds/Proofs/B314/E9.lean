module
public import LeapsInBounds.Proofs.B314.E8
import all LeapsInBounds.Proofs.B314.E8
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p9:Nat:=eval% number "$mZ.DXjAo.*,VdbCB1ZG32<tQ6mqi^k(OMDSOTQv3pJnP^G%XAes^.:G5nUqLIm84oBX]1glXOSZ9W1qm,%_CUs-*=T32vP=vJR$)=r5%9*nE(PTfdNm8Nfavb6p:na*-TLfv.T$AaqXswmHuC%ttbdKS@4Y_:vx;G%4LKvC0,_11</5JdK8P(<:j3e[befIT'n0'uRwm;5>f8p*x`kF'f;7W'4_K]9(E#j0i:SEk4+qlNksaW#Koa=[*.=1PHCnUD<xrg#tVVi4;k/T1?D?k/Y9DOItR(n['iYHXB.()K*UxIH=]o@HECJ9]#Z:jW+Gs/#U$Agsau6lYVDL7+DZ4LG.%[i('bw929f*NY4Ct@GO/$$BQ&nXW"
def s9:List Board:=eval% run 11 299 p9 s8
theorem c9:run 11 299 p9 s8=s9:=by decide +kernel
