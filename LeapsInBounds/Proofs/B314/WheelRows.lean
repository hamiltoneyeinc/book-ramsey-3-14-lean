module
public import LeapsInBounds.Proofs.B314.Guided
public import LeapsInBounds.Proofs.B314.WheelDecode
public import LeapsInBounds.Proofs.B314.RankSix
public import LeapsInBounds.Proofs.B314.RankEight
public import LeapsInBounds.Proofs.B314.RankFifteen

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- A neighbour of either tip that misses both shared rim positions
cannot occupy all four other positions on that parity. -/
def slot (i y:ℕ):ℤ:=
  let b:=fun j => (bit y ((i+j)%8):ℤ)
  if b 1+b 5=0 ∧ b 0+b 2+b 4+b 6<4 then 1 else 0

def Paired (A:M) (p:V) (f:ℕ→V):Prop:=
  ∃ k<2, ∀ i:ℕ, i=k∨i=k+2 →
    ∃ u∈blueNeighbors A p, ∃ v∈blueNeighbors A p,
      A (f i) u=1 ∧ A (f (i+1)) u=1 ∧ A (f (i+1)) v=1 ∧ A (f (i+2)) v=1 ∧
      A u v=0 ∧ 4≤common A u v ∧ 21≤deg A u+deg A v

theorem paired {A:M} {p:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 8 x) (h:Avoid A):Paired A p f:= by
  let B:=blueNeighbors A p
  have pick:∃ k<2, ∀ i:ℕ, i=k∨i=k+2 → ∑ z∈B,slot i (x z)=4:= by
    let m:=fun y => ((B.filter fun z => x z=y).card:ℤ)
    have count (i a b c d:ℕ) (e:(words 8).all fun y => slot i y ==
        ((if y=a then (1:ℤ) else 0)+(if y=b then 1 else 0)+
        (if y=c then 1 else 0)+(if y=d then 1 else 0))):
        ∑ z∈B,slot i (x z)=m a+m b+m c+m d:= by
      have eq (z:V) (hz:z∈B):=beq_iff_eq.mp (List.all_eq_true.mp e _ (w.realizes z hz).1)
      rw [sum_congr rfl eq]
      simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,m]
    obtain ⟨a,s,e⟩:=w.eight
    change [37,41,51,73,74,82,85,102,146,148,153,164,170,204].map m = _ at e
    simp only [List.map_cons,List.map_nil,List.cons.injEq,eq_self,and_true] at e
    rcases s with s|s
    · refine ⟨1,by decide,?_⟩
      rintro i (rfl|rfl)
      · rw [count 1 51 153 41 146 (by decide +kernel)]; omega
      · rw [count 3 102 204 74 164 (by decide +kernel)]; omega
    refine ⟨0,by decide,?_⟩
    rintro i (rfl|rfl)
    · rw [count 0 153 204 73 148 (by decide +kernel)]; omega
    · rw [count 2 51 102 37 82 (by decide +kernel)]; omega
  obtain ⟨k,hk,pick⟩:=pick
  refine ⟨k,hk,?_⟩
  intro i hi
  obtain ⟨u,hu,a,b,_⟩:=w.arc.tip h i
  obtain ⟨v,hv,c,d,_⟩:=w.arc.tip h (i+1)
  change A (f (i+2)) v=1 at d
  obtain ⟨_,_,_,_,au,bu,r⟩:=w.tight h i u hu a b
  obtain ⟨_,_,_,_,cv,dv,s⟩:=w.tight h (i+1) v hv c d
  have cap (y:V) (j l:ℕ) (e:A (f j) y=1) (g:A (f l) y=1) (q:A (f j) (f l)=1):
      ∑ z∈B,A (f j) z*A y z≤1:= by
    have t:=w.arc.splitCommon h (f j) y
    have low:=single_le_sum (f:=fun a => A (f a) (f j)*A (f a) y)
      (fun a _ => by rcases h.binary (f a) (f j) with o|o <;>
        rcases h.binary (f a) y with u|u <;> simp [o,u])
      (mem_range.mpr (Nat.mod_lt l (by decide:0<8)))
    rw [w.arc.modEq,rev h q,g,one_mul] at low
    have:=h.red_cap _ _ e
    unfold B
    omega
  have line (z:V) (hz:z∈B):
      A u z + A v z ≤ A u z*A v z + slot i (x z) +
        A (f (i+1)) z*A u z + A (f (i+5)) z*A u z +
        A (f (i+1)) z*A v z + A (f (i+5)) z*A v z:= by
    have bitAt (j:ℕ):(bit (x z) ((i+j)%8):ℤ)=A (f (i+j)) z:=
      ((w.realizes z hz).2 _ (Nat.mod_lt _ (by decide))).trans (by rw [w.arc.modEq])
    have val:slot i (x z) = if A (f (i+1)) z+A (f (i+5)) z=0 ∧
        A (f i) z+A (f (i+2)) z+A (f (i+4)) z+A (f (i+6)) z<4 then 1 else 0:=by
      simp only [slot,bitAt]
      rfl
    rw [val]
    have ru:=r z hz
    have sv:=s z hz
    simp only [Arc.spend,Nat.add_assoc,Nat.reduceAdd] at ru sv
    have:=h.binary (f i) z
    have:=h.binary (f (i+1)) z
    have:=h.binary (f (i+2)) z
    have:=h.binary (f (i+4)) z
    have:=h.binary (f (i+5)) z
    have:=h.binary (f (i+6)) z
    have nn (j l:ℕ):0≤A (f j) z*A (f l) z:=by
      rcases h.binary (f j) z with g|g <;> rcases h.binary (f l) z with q|q <;> simp [g,q]
    have:=nn (i+2) (i+3)
    have:=nn (i+3) (i+4)
    rcases h.binary u z with e|e <;> rcases h.binary v z with g|g <;>
      simp only [e,g,mul_one,mul_zero] at ru sv ⊢ <;> split <;> omega
  have upper:=sum_le_sum line
  simp only [sum_add_distrib,pick i hi] at upper
  have r1:=cap u (i+1) i b a (w.arc.run i).1.qy.1
  have r2:=cap u (i+5) (i+4) bu.1 au.1 (w.arc.run (i+4)).1.qy.1
  have r3:=cap v (i+1) (i+2) c d (rev h (w.arc.run (i+1)).1.qy.1)
  have r4:=cap v (i+5) (i+6) cv.1 dv.1 (rev h (w.arc.run (i+5)).1.qy.1)
  have extras:2≤∑ z∈B,A u z*A v z:=by
    linarith! only [upper,r1,r2,r3,r4,(w.arc.load h hu).2,(w.arc.load h hv).2]
  have sub:({(i+1)%8,(i+5)%8}:Finset ℕ)⊆range 8:=by
    simp [insert_subset_iff,Nat.mod_lt _ (by decide:0<8)]
  have low:=sum_le_sum_of_subset_of_nonneg (f:=fun j => A (f j) u*A (f j) v) sub
    (fun j _ _ => by rcases h.binary (f j) u with e|e <;> rcases h.binary (f j) v with g|g <;> simp [e,g])
  rw [sum_pair (by omega),w.arc.modEq,w.arc.modEq,b,c,bu.1,cv.1] at low
  have bound:4≤common A u v:=by
    unfold B at extras
    linarith only [low,extras,w.arc.splitCommon h u v]
  have blue:=(h.binary u v).resolve_right fun e => by have:=h.red_cap _ _ e; omega
  have ne:u≠v:=by
    intro eq
    subst v
    have:=w.arc.four h i hu
    have:=h.binary (f (i+3)) u
    omega
  exact ⟨u,hu,v,hv,a,b,c,d,blue,bound,by have:=blueBound h ne blue; omega⟩
end LeapsInBounds.Proofs.B314.Triangle.Profile

namespace LeapsInBounds.Proofs.B314.Search

theorem rank6:solved 6:=solved_of_dead
    (done check6_0)

theorem rank8:solved 8:=solved_of_dead
    (rewind check8_0
    (rewind check8_1
    (rewind check8_2
    (rewind check8_3
    (rewind check8_4
    (rewind check8_5
    (rewind check8_6
    (rewind check8_7
    (rewind check8_8
    (done check8_9))))))))))

theorem rank15:solved 15:=solved_of_dead
    (rewind check15_0
    (rewind check15_1
    (rewind check15_2
    (rewind check15_3
    (rewind check15_4
    (rewind check15_5
    (done check15_6)))))))

open Triangle Finset Base

abbrev RemainingWheel:=WheelCases fun A p f n x =>
  (n=8→Profile.Paired A p f) ∧ (n=12→Profile.RowCounts (blueNeighbors A p) x)

theorem upper32_of_remaining (wheel:RemainingWheel)
    (replay:∀ i < 36, i≠0→ i≠1→ i≠5→ i≠6→ i≠8→ i≠15→ solved i):
    LeapsInBounds.BookRamsey.UpperBound 3 14 32:= by
  apply upper32_of_guided
  · intro A h p f n x u v eight twelve _
    refine wheel h u v eight twelve ⟨?_,?_⟩
    · rintro rfl; exact u.paired h
    rintro rfl
    exact u.rowCounts h
  intro i hi a b c
  by_cases d:i=6
  · exact d.symm ▸ rank6
  by_cases e:i=8
  · exact e.symm ▸ rank8
  by_cases f:i=15
  · exact f.symm ▸ rank15
  exact replay i hi a b c d e f
