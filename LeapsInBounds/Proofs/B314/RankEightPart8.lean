module
public import LeapsInBounds.Proofs.B314.RankEightPart7
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart7
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_7:Nat:=eval% number "c-(N/:`Qh1G=Obf'*CuG)0:%?<N>l_`dvMdK6&w7q$+4ArF@Mw<`tf>50Ks55D)/[EVLR,=SYF]7Idx=?as9l?^kY6>[htNT5k28cplKQ@<t-#(q^8xFIY6N5Valp0^[98]LM@#h^#SxlJm:KLgD`%/kqVdj<Gr>Ai.8H^O?;fqDmHwI46HEnbY_]_%7/9YVIkBs@$W`nkTmx3e@ud`c^CN<&N#Ys?$gC=F'*4Q_kW]&.4fpvTeDbI,AEUe9cBH0^.1*mR[?$f;7sl@*0@C/.LSK)fYwON:n4RxT=i0C)6LV6'F(G/<?V"
def rest8_7:List Board:=eval% run 8 248 plan8_7 rest8_6
theorem check8_7:run 8 248 plan8_7 rest8_6=rest8_7:= by decide +kernel
