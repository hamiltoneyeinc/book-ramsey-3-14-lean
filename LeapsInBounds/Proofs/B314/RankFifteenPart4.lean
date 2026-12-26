module
public import LeapsInBounds.Proofs.B314.RankFifteenPart3
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankFifteenPart3
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan15_3:Nat:=eval% number ")K=jk0r:#wlxjN.kc7x`=Ji$QG9FhQP>ac0saM4--KZ?+r?cF6+999GuS7es;R9Fw@R7LBaP;XFEH6Z43rlf;[$WUCCWvcu@;s#Io)S>%t:d3pJZGq;2E)E[77@Rbj,kjYuh<9Xo;t/ka2oSAX?Vg1.j?$R<.fOI:2;=.&W0@Yr4GLge(s3gCrC(8J6G[,nNuF5xJ]DoHq**AF#)lIr:)Y)&PYIKK$T6iCsDiU-a'6JY5NC"
def rest15_3:List Board:=eval% run 15 192 plan15_3 rest15_2
theorem check15_3:run 15 192 plan15_3 rest15_2=rest15_3:= by decide +kernel
