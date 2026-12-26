module
public import LeapsInBounds.Proofs.B314.WheelPair

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Profile
open Finset Base
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Eight (A:M) (p:V) (x:V→ℕ):=
  let m:=fun i => (((blueNeighbors A p).filter fun z => x z=i).card:ℤ)
  ∃ a:ℤ, (a=1∨a=2) ∧
    [37,41,51,73,74,82,85,102,146,148,153,164,170,204].map m =
    [3-a,a,1,3-a,a,3-a,a,1,a,3-a,1,a,3-a,1]

/-- The two vectors are interchanged by a one-position rotation. -/
theorem eight {A:M} {p:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 8 x):Eight A p x:= by
  let B:=blueNeighbors A p
  let m:=fun i => (((blueNeighbors A p).filter fun z => x z=i).card:ℤ)
  let cnt:=fun (q:List ℕ) (u:ℕ) => (q.map fun i => if u=i then (1:ℤ) else 0).sum
  have total (q:List ℕ):∑ z∈B,cnt q (x z)=(q.map m).sum:= by
    induction q with
    | nil => simp [cnt]
    | cons i l ih =>
      unfold cnt at *
      simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih,←sum_filter,sum_const,nsmul_eq_mul,
        mul_one]
      rfl
  have eq (g:ℕ→ℤ) (q:List ℕ) (t:(words 8).all fun u => g u==cnt q u):
      ∑ z∈B,g (x z)=(q.map m).sum:= by
    rw [←total]
    exact sum_congr rfl fun z hz => beq_iff_eq.mp (List.all_eq_true.mp t _ (w.realizes z hz).1)
  have col (i:ℕ) (hi:i<8) (q:List ℕ)
      (t:(words 8).all fun u => (bit u i:ℤ)==cnt q u): (q.map m).sum=8:=
    (eq (fun u => bit u i) q t).symm.trans (w.columns i hi)
  have adj (i:ℕ) (hi:i<8) (q:List ℕ)
      (t:(words 8).all fun u => (bit u i:ℤ)*bit u ((i+1)%8)==cnt q u): (q.map m).sum=1:=
    (eq (fun u => (bit u i:ℤ)*bit u ((i+1)%8)) q t).symm.trans (w.adjacent i hi)
  have ub (i j:ℕ) (hi:i<8) (hj:j<8) (ne:i≠j) (q:List ℕ)
      (t:(words 8).all fun u => (bit u i:ℤ)*bit u j==cnt q u): (q.map m).sum≤4:=
    (eq (fun u => (bit u i:ℤ)*bit u j) q t).symm.trans_le (w.bound i hi j hj ne)
  have h0:=col 0 (by decide) [37,41,51,73,85,153] (by decide +kernel)
  have h1:=col 1 (by decide) [51,74,82,102,146,170] (by decide +kernel)
  have h2:=col 2 (by decide) [37,85,102,148,164,204] (by decide +kernel)
  have h3:=col 3 (by decide) [41,73,74,153,170,204] (by decide +kernel)
  have h4:=col 4 (by decide) [51,82,85,146,148,153] (by decide +kernel)
  have h5:=col 5 (by decide) [37,41,51,102,164,170] (by decide +kernel)
  have h6:=col 6 (by decide) [73,74,82,85,102,204] (by decide +kernel)
  have h7:=col 7 (by decide) [146,148,153,164,170,204] (by decide +kernel)
  have p0:=adj 0 (by decide) [51] (by decide +kernel)
  have p1:=adj 1 (by decide) [102] (by decide +kernel)
  have p2:=adj 2 (by decide) [204] (by decide +kernel)
  have p3:=adj 3 (by decide) [153] (by decide +kernel)
  have u0:=ub 0 4 (by decide) (by decide) (by decide) [51,85,153] (by decide +kernel)
  have u1:=ub 1 5 (by decide) (by decide) (by decide) [51,102,170] (by decide +kernel)
  have all:([37,41,51,73,74,82,85,102,146,148,153,164,170,204].map m).sum=19:= by
    rw [←eq (fun _ => 1) _ (by decide +kernel),sum_const,nsmul_eq_mul,mul_one]
    exact w.rows
  unfold Eight
  refine ⟨m 85,?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.cons.injEq,
    eq_self,true_and,and_true,add_zero,m] at h0 h1 h2 h3 h4 h5 h6 h7 p0 p1 p2 p3 u0 u1 all ⊢
  omega

/-- Every tip on an eight-cycle is full on all four incident rim edges.
Its five exterior neighbours include the opposite tip. -/
def Tight (A:M) (p:V) (f:ℕ→V):=
  ∀ i u, u∈blueNeighbors A p → A (f i) u=1 → A (f (i+1)) u=1 →
    10≤deg A u ∧ deg A u-common A p u=5 ∧
    Full A (f i) u ∧ Full A (f (i+1)) u ∧ Full A (f (i+4)) u ∧ Full A (f (i+5)) u ∧
    ∀ z∈blueNeighbors A p, A u z=Arc.spend A f u i z+Arc.spend A f u (i+4) z+
      A (f (i+2)) z*A (f (i+3)) z

theorem tight {A:M} {p:V} {f:ℕ→V} {x:V→ℕ} (w:Profile A p f 8 x) (h:Avoid A):Tight A p f:= by
  intro i u hu a b
  obtain ⟨v,hv,t⟩:=(w.arc.shift i).word h hu
  have x0:=t 0 (by decide)
  have x1:=t 1 (by decide)
  rw [Nat.add_zero,a] at x0
  rw [b] at x1
  norm_num at x0 x1
  have m:v∈(words 8).filter marked:=List.mem_filter.mpr ⟨hv,by simp [marked,x0,x1]⟩
  rw [show (words 8).filter marked=[51] by decide +kernel,List.mem_singleton] at m
  subst v
  exact w.arc.doubleMark h hu i a b (by rw [←t 4 (by decide)]; decide)
    (by rw [←t 5 (by decide)]; decide)
