module
public import LeapsInBounds.Proofs.B314.RankEightPart2
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart2
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_2:Nat:=eval% number "BrFP61q0uV.PV#7MVI7E:_ExKO6@Pc`M<,o*n-,FRh#Q[H03m%wL@+%#rb)W.LElDbg(iha*x6Bn=+4J4Gq'oHCbb(9GjTXL'2gw-D0I:o3NGf87?lubqF?cOTNDI>8/erXAfpc_RJXDR;_O#d[E037P;^O=dDi&1NJ*URhA9XS(Rw>ID_PV&,9FBsTgd9=HE^?@od]onvj@q.8(A%F*UeAP2v)%:'VdivYWAlMSbquNCb0d&:Eh[Z_n3/sS%V*rn[5+DAwng]KF8fHMl,B6fU#0j7$JWYd)Xfdj>cGK):EI=dfRx@6m7@^BP[&CLoKpwYTUcQ>;16x'0f"
def rest8_2:List Board:=eval% run 8 268 plan8_2 rest8_1
theorem check8_2:run 8 268 plan8_2 rest8_1=rest8_2:= by decide +kernel
