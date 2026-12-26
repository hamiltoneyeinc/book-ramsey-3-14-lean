module
public import LeapsInBounds.Proofs.B314.RankOnePart3
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankOnePart3
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan1_3:Nat:=eval% number "40_8/bXto98X8TX1ZrOj%2jr2BH6X4LTt0_Ttqgqr09lKb[[n>BCt@E/TX2#Jg#AZg*Soa$`4i(Z4m1XJpL?qe+o+a:R+::plal/$hj9:onhP3[@HA;MVGZ/&4v#U.pa/Z%2iADI*[w=mbvx511n<5HIP*YIVC]7(E2jg=j[I>57<wgC,%9ZIMn:vHCk22W@du>uC#Z#u9PgO#^@(C77fpxIA_(Rg`Sij-%CU/em2+Sv0t&fw;S"
theorem check1_3:run 1 195 plan1_3 rest1_2=[]:= by decide +kernel
