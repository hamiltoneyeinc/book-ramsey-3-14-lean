module
public import LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan1_0:Nat:=eval% number "&;Z,feh^T*mU*iXMD.sl&]k%#$Qq;b07nO<,:-bU@UKGN8?i&e_I@QD10Nvs=+$[&MIm-wNA@*mf/V+f,0DWn(:OBs0__`do-Bw.wc[H,`e9P2.Tj6@B#LRq4KXpQfr#&Dp-6v[di`J+w%v/T>%hGpLQO2:dO,rF4@7LED565TMiDJxgIDxOMWf#*m6YjAF68fGwu6A<<S"
def rest1_0:List Board:=eval% run 1 162 plan1_0 [seed 1]
theorem check1_0:run 1 162 plan1_0 [seed 1]=rest1_0:= by decide +kernel
