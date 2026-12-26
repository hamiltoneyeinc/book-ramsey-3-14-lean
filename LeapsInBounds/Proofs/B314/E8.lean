module
public import LeapsInBounds.Proofs.B314.E7
import all LeapsInBounds.Proofs.B314.E7
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def p8:Nat:=eval% number "A=G5vdGr&fqNt8uHXYvS_P:qiu/GL,vFvsPdwI*J:--_egi<TJv',)[rWLPU#Dwm5wcJWPS%.MR''A=b`9<10^W1/I.6^TSZ:=-@o8lO`b:f&F>bt3xVdUs<tNR=psGw<d$8'0O/dA5q`FfQJIH(a,h(L#C<#,Ox.&EMe=Q7aw2?&80WsxA0LxHQ1l:.iu*&l>#``8#2hL3)Cl*[%=>[>3Q@^Fek6&(:3bXD@po@%RrBoqugkXOMJJdI$6QTAtIoRo:CnT4s"
def s8:List Board:=eval% run 11 212 p8 s7
theorem c8:run 11 212 p8 s7=s8:=by decide +kernel
