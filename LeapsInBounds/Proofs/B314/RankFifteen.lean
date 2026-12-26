module
public import LeapsInBounds.Proofs.B314.RankFifteenPart6
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart6
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_6:Nat:=eval% number "30r)fX&v?g#4=?T@l)`B;nR4f=P'[8<MxrLYY2aMeh0q@'JAN67'PHeHQ%8fDK#8B]qArq<oTEwMp;cgZQ3^M@jQ%mD(o,I^?h2WpaZ%8-MkD>r5KjsS)fKxnZ_e?5K>kt(Gx>5wOkIcEl6a+4oB.YRTqrJwkl>frb%b&of9F#5A5EL5`DPa3K>/6cK4LP,t;(B>&0Y3uo62'c&/&<S1b(on%V'R`Cu%;&6:D=HulP%pw<x?qIa<#kbbsxDcc0"
theorem check15_6:run 15 204 plan15_6 rest15_5=[]:= by decide +kernel
