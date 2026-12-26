module
public import LeapsInBounds.Proofs.B314.RankEightPart8
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Numbers
import all LeapsInBounds.Proofs.B314.RankEightPart8
@[expose] public section
namespace LeapsInBounds.Proofs.B314.Search
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def plan8_8:Nat:=eval% number "':7m-x7#W*MN'_dCQ0$aeU0IwD->&e;Bf*B);w=<i,NhA)0U)m'tX@BZql[=ci@xNYba=Ftq.]Ysov4VOodVR]hREfJ,a$W3RxF%8'_ar=E_k8SuHs;h1b1jP@,35oCx:-o:&tA$V+v8:9/b]Snwj?0gUunjJ4ivX^paOcvpsYAO>+(=E5/==frAvG8?RN7Q`wB(e,Ngm80du4XSNi6q*`>^Rl4%cU*N0c+8h/R;.NS4THS0S&tg`&`_iGgV09+[<qx<4o<0-lef(NHAhDh`xe)1-wRVt-JX"
def rest8_8:List Board:=eval% run 8 231 plan8_8 rest8_7
theorem check8_8:run 8 231 plan8_8 rest8_7=rest8_8:= by decide +kernel
