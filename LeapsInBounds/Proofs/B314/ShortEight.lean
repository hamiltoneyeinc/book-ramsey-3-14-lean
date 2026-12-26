module
public import LeapsInBounds.Proofs.B314.ElevenProof
public import LeapsInBounds.Proofs.B314.WheelEight

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Short
open Finset Base Eleven
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {A:M} {p:V} {f:ℕ→V} {x:V→ℕ}

theorem ordered {r:List ℕ} {B:Finset V} (sz:(B.card:ℤ)=19) (len:r.length=19)
    (e:∀ t∈r, num B x t = (r:Multiset ℕ).count t): ∃ l,Order B l ∧ l.map x=r:=by
  apply realize sz
  have eq:(r:Multiset ℕ)=B.val.map x:=by
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) ?_
    · intro t
      by_cases m:t∈r
      · have d:=e t m
        simp only [num,eqv,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at d
        rw [Multiset.count_map]
        have c:((B.filter fun z => t=x z).card:ℤ)=(r:Multiset ℕ).count t:=by simpa [eq_comm] using d
        exact (Int.ofNat_inj.mp c).symm.le
      rw [Multiset.count_eq_zero.mpr (by simpa using m)]
      exact Nat.zero_le _
    simp [len]
    omega
  intro g
  have s:=congrArg (fun q:Multiset ℕ => (q.map g).sum) eq
  rw [Multiset.map_coe,Multiset.sum_coe,Multiset.map_map] at s
  exact s

/-- Multiplication by two modulo 511 rotates a nine-bit word. -/
def Nine (A:M) (p:V) (x:V→ℕ):=
  let m:=num (blueNeighbors A p) x
  ∀ i<9, m (73*2^i%511)+m (85*2^i%511)=2 ∧ m (83*2^i%511)=1

theorem nine {A:M} {p f x} (w:Profile A p f 9 x):Nine A p x:=by
  let c (i t:ℕ):ℤ:=bit t (i%9)
  let a (i t:ℕ):=c i t*c (i%9+1) t
  let g (i y t:ℕ):ℤ:=if t=y*2^i%511 then 1 else 0
  have check:(List.range 9).all (fun i => (words 9).all fun t =>
      (g i 73 t + g i 85 t == 1-c (i+7) t-c (i+8) t-a i t-a (i+5) t+a (i+7) t) &&
      (g i 83 t == a i t))=true:=by decide +kernel
  intro i hi
  unfold num eqv
  have eq (z:V) (hz:z∈blueNeighbors A p):=
    List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_range.mpr hi)) _ (w.realizes z hz).1
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  have col (j:ℕ):∑ z∈blueNeighbors A p,c j (x z)=8:=w.columns _ (Nat.mod_lt j (by decide))
  have adj (j:ℕ):∑ z∈blueNeighbors A p,a j (x z)=1:=w.adjacent _ (Nat.mod_lt j (by decide))
  have s:=sum_congr rfl fun z hz => (eq z hz).1
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,w.rows,col,col,adj,adj,adj] at s
  exact ⟨s.trans (by decide),(sum_congr rfl fun z hz => (eq z hz).2).trans (adj i)⟩


def low (i:ℕ):=73*2^i%511

theorem lowCount (w:Profile A p f 9 x) (i:ℕ) (hi:i<3):
    num (blueNeighbors A p) x (low i) =
      ∑ z∈blueNeighbors A p,A (f i) z * A (f (i+3)) z * A (f (i+6)) z:=by
  have q:(List.range 3).all fun j => (words 9).all fun t =>
      eqv (low j) t == (b t j:ℤ)*b t (j+3)*b t (j+6):=by decide +kernel
  apply sum_congr rfl
  intro z hz
  rw [←val w hz (show i<9 by omega),←val w hz (show i+3<9 by omega),←val w hz (show i+6<9 by omega)]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp q i (List.mem_range.mpr hi))
    (x z) (w.realizes z hz).1)

theorem lowSum (w:Profile A p f 9 x):
    let m:=num (blueNeighbors A p) x
    m 73+m 146+m 292=4:=by
  have q:(words 9).all fun t => eqv 73 t + eqv 146 t + eqv 292 t == 4-(hits 9 t:ℤ):=by
    decide +kernel
  have e:=sum_congr (s₁:=blueNeighbors A p) rfl fun z hz =>
    beq_iff_eq.mp (List.all_eq_true.mp q (x z) (w.realizes z hz).1)
  have r:∑ z∈blueNeighbors A p,(hits 9 (x z):ℤ)=72:=by
    have d (z:V):(hits 9 (x z):ℤ)=∑ i∈range 9,(bit (x z) i:ℤ):=by
      rw [hits,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
    simp_rw [d]
    rw [sum_comm,sum_congr rfl (fun i hi => w.columns i (mem_range.mp hi))]
    norm_num
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,w.rows,r,sum_add_distrib,sum_add_distrib] at e
  exact e.trans (by decide)


def a8 : List ℕ:=[51,102,204,153,37,41,41,73,74,74,82,85,85,146,146,148,164,164,170]

def pool8:List ℕ:=[37,41,51,73,74,82,85,102,146,148,153,164,170,204]

theorem eightCount (w:Profile A p f 8 x):
    ∃ a:ℤ, (a=1∨a=2) ∧ pool8.map (num (blueNeighbors A p) x) =
    [3-a,a,1,3-a,a,3-a,a,1,a,3-a,1,a,3-a,1]:=by
  obtain ⟨a,s,e⟩:=w.eight
  refine ⟨a,s,?_⟩
  unfold num
  simpa only [pool8,eqv,←sum_filter,sum_const,nsmul_eq_mul,mul_one] using e

theorem profiles8 (h:Avoid A) (w:Profile A p f 8 x):
    ∃ g y l,Profile A p g 8 y ∧ Order (blueNeighbors A p) l ∧ l.map y=a8:=by
  have pick:∃ g y,Profile A p g 8 y ∧ num (blueNeighbors A p) y 85=2:=by
    obtain ⟨a,s,e⟩:=eightCount w
    simp only [pool8,List.map_cons,List.map_nil,List.cons.injEq,eq_self,and_true] at e
    rcases s with rfl|rfl
    · obtain ⟨y,u⟩:=(w.arc.shift 1).toProfile h
      refine ⟨_,_,u,?_⟩
      have t:(words 8).all fun i => (words 8).all fun j =>
          !((List.range 8).all fun k => b j k==digit 8 i (1+k)) || eqv 85 j==eqv 170 i:=by
        decide +kernel
      have q:num (blueNeighbors A p) y 85=num (blueNeighbors A p) x 170:=by
        apply sum_congr rfl
        intro z hz
        have v:=List.all_eq_true.mp (List.all_eq_true.mp t _ (w.realizes z hz).1) _ (u.realizes z hz).1
        have k: (List.range 8).all fun k => b (y z) k==digit 8 (x z) (1+k):=by
          apply List.all_eq_true.mpr
          intro k hk
          apply beq_iff_eq.mpr
          exact Int.ofNat_inj.mp ((val u hz (List.mem_range.mp hk)).trans (dig w hz _).symm)
        simpa [k] using v
      omega
    exact ⟨_,_,w,by omega⟩
  obtain ⟨g,y,u,a⟩:=pick
  obtain ⟨d,_,e⟩:=eightCount u
  have b:d=2:=by
    simp only [pool8,List.map_cons,List.map_nil,List.cons.injEq,eq_self,and_true] at e
    omega
  subst d
  have m:pool8.map (num (blueNeighbors A p) y) =
      pool8.map (fun t => ((a8:Multiset ℕ).count t:ℤ)):=e.trans (by decide +kernel)
  obtain ⟨l,o,t⟩:=ordered (r:=a8) u.rows rfl (fun z hz => List.map_eq_map_iff.mp m z
    ((List.all_eq_true.mp (show a8.all (· ∈ pool8) from by decide +kernel) z hz) |> of_decide_eq_true))
  exact ⟨_,_,_,u,o,t⟩


def a9 : List ℕ:=[83,166,332,153,306,101,202,404,297,73,73,146,146,340,340,165,165,298,298]
def b9 : List ℕ:=[83,166,332,153,306,101,202,404,297,73,73,146,292,170,340,338,165,149,298]

def copies (d:Bool) (t:ℕ):ℕ:=
  if t=73 then 2 else if t=146 then (if d then 2 else 1) else if d then 0 else 1

theorem rotated (h:Avoid A) (w:Profile A p f 9 x):
    ∃ g y,Profile A p g 9 y ∧
      num (blueNeighbors A p) y 73=2 ∧ 1≤num (blueNeighbors A p) y 146:=by
  let m:=num (blueNeighbors A p) x
  have bounds (i:ℕ) (hi:i<3):0≤m (low i) ∧ m (low i)≤2:=by
    refine ⟨signs _ _ _,?_⟩
    have q:=signs (blueNeighbors A p) x (85*2^i%511)
    have e:=(nine w i (by omega)).1
    unfold m low
    omega
  obtain ⟨k,hk,a,c⟩:∃ k<3,m (low k)=2 ∧ 1≤m (low ((k+1)%3)):=by
    have l:0≤m 73 ∧ m 73≤2:=bounds 0 (by decide)
    have r:0≤m 146 ∧ m 146≤2:=bounds 1 (by decide)
    have s:0≤m 292 ∧ m 292≤2:=bounds 2 (by decide)
    have t:m 73+m 146+m 292=4:=lowSum w
    by_cases v:m 73=2 ∧ 1≤m 146
    · exact ⟨0,by decide,v⟩
    by_cases u:m 146=2 ∧ 1≤m 292
    · exact ⟨1,by decide,u⟩
    exact ⟨2,by decide,show m 292=2 ∧ 1≤m 73 by omega⟩
  obtain ⟨y,u⟩:=(w.arc.shift k).toProfile h
  refine ⟨_,_,u,?_,?_⟩
  · rw [←a]
    exact (lowCount u 0 (by decide)).trans (lowCount w k hk).symm
  apply c.trans
  apply le_of_eq
  unfold m
  rw [lowCount w _ (Nat.mod_lt _ (by decide)),show 146=low 1 by rfl,lowCount u _ (by decide)]
  apply sum_congr rfl
  intro z _
  have per:f 9=f 0:=w.arc.period 0
  interval_cases k <;> norm_num [per]
  ring

theorem profiles9 (h:Avoid A) (w:Profile A p f 9 x):
    ∃ g y l,Profile A p g 9 y ∧ Order (blueNeighbors A p) l ∧ (l.map y=a9 ∨ l.map y=b9):=by
  obtain ⟨g,y,u,a,c⟩:=rotated h w
  let m:=num (blueNeighbors A p) y
  let d:=decide (m 146=2)
  let r:=if d then a9 else b9
  have q:∀ i<9,m (low i)=copies d (low i):=by
    have v:m 73+m 146+m 292=4:=lowSum u
    have j:0≤m 292:=signs _ _ _
    change m 73=2 at a
    change 1≤m 146 at c
    have e:(List.range 9).all fun i => low i==73 || low i==146 || low i==292:=by decide +kernel
    intro i hi
    have t:=List.all_eq_true.mp e i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,beq_iff_eq] at t
    rcases t with (t|t)|t <;> rw [t] <;> simp [copies,d] <;> omega
  have test:r.all fun t => (List.range 9).any fun i =>
      let n:=((r:Multiset ℕ).count t:ℤ)
      (t==83*2^i%511 && n==1) || (t==low i && n==copies d (low i)) ||
        (t==85*2^i%511 && n+copies d (low i)==2):=by
    unfold r
    cases d <;> decide +kernel
  obtain ⟨l,o,e⟩:=ordered (x:=y) (r:=r) u.rows (by unfold r; cases d <;> rfl) (by
    intro t ht
    obtain ⟨i,hi,z⟩:=List.any_eq_true.mp (List.all_eq_true.mp test _ ht)
    have a1:=nine u i (List.mem_range.mp hi)
    have a2:=q i (List.mem_range.mp hi)
    unfold low m at *
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at z
    rcases z with (⟨rfl,z⟩|⟨rfl,z⟩)|⟨rfl,z⟩ <;> omega)
  refine ⟨_,_,_,u,o,?_⟩
  rw [e]
  unfold r
  split <;> simp
