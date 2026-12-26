module
public import LeapsInBounds.Proofs.B314.E6
import all LeapsInBounds.Proofs.B314.E6
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p7:Nat:=eval% number "(cI_Jur*M@/aG3fY]#5;K/UR=,O4lM_*#51C*4OIQ-7mRo?^5j7O@+K(W<63+fb,.'$*>ZK0*mXbx$3d;eDHKDIkpN/Y*<_Kt0<6AgQPU)TjJJH'G`)^N2K>FBi/5nA_FT>1gj<j0jSU2sg%NqpP%jV/*(Ds->88Lha2)f*J%-j+/;%jdnQA&rq7dkgthUi0FDYBfTir`u"
def s7:List Board:=eval% run 11 162 p7 s6
theorem c7:run 11 162 p7 s6=s7:=by decide +kernel
