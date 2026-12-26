module

public import LeapsInBounds.Proofs.B314.Triangle

@[expose] public section

namespace LeapsInBounds.Proofs.B314.Packed
open Finset Base
set_option maxHeartbeats 1500000

/-- Each incidence occupies the low bit of a six-bit digit. -/
def pack (S:Finset V):=∑ i∈S, 64 ^ i.val
def size (x:ℕ):=x % 63

theorem size_pack (S:Finset V):size (pack S)=S.card:= by
  have cap:=card_le_univ S
  rw [Fintype.card_fin] at cap
  unfold size pack
  rw [sum_nat_mod]
  have one (i:V):64 ^ i.val % 63=1:= by rw [Nat.pow_mod]; simp
  simp only [one,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  exact Nat.mod_eq_of_lt (by omega)

theorem bits (S:Finset V) (j:ℕ):
    (pack S).testBit j=true↔∃ i∈S, 6*i.val=j:= by
  induction S using induction_on_max generalizing j with
  | empty => simp [pack]
  | insert a S lt ih =>
    have small:pack S < 2 ^ (6*a.val):= by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨k,hk,e⟩:=(ih i).mp hit
      have:k.val < a.val:=lt k hk
      omega
    have ne:a∉S:= fun ha => (lt_irrefl a) (lt a ha)
    have step:pack (insert a S)=pack S ||| 2 ^ (6*a.val):= by
      rw [Nat.or_two_pow_eq_add_of_lt small,pow_mul,add_comm]
      exact sum_insert ne
    rw [step,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq]
    simp [or_comm]

theorem meet (S T:Finset V):pack S &&& pack T=pack (S∩T):= by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,bits,bits,bits]
  constructor
  · rintro ⟨⟨a,p,e⟩,b,q,d⟩
    have:a=b:=Fin.ext (by omega)
    exact ⟨a,mem_inter.mpr ⟨p,this.symm ▸ q⟩,e⟩
  rintro ⟨i,m,e⟩
  exact ⟨⟨i,(mem_inter.mp m).1,e⟩,i,(mem_inter.mp m).2,e⟩

theorem union (S T:Finset V):pack S ||| pack T=pack (S∪T):= by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,bits,mem_union,or_and_right,exists_or]

theorem diff (S T:Finset V):pack S - (pack S &&& pack T)=pack (S \ T):= by
  rw [meet]
  apply Nat.sub_eq_of_eq_add
  have d:Disjoint (S \ T) (S∩T):=disjoint_left.mpr fun _ m p =>
    (mem_sdiff.mp m).2 (mem_inter.mp p).2
  unfold pack
  rw [←sum_union d,sdiff_union_inter]

theorem prefixes {α:Type} (C:V→α) (S:Finset V):
    ∃ p:Equiv.Perm V, (∀ i, C (p i)=C i) ∧
      ∀ i j, i < j→C i=C j→p j∈S→p i∈S:= by
  classical
  let G:=univ.filter (fun p:Equiv.Perm V => ∀ i, C (p i)=C i)
  let w (p:Equiv.Perm V) (i:V):= if p i∈S then i.val else 0
  have good (p:Equiv.Perm V):p∈G↔∀ i, C (p i)=C i:= by simp [G]
  obtain ⟨p,hp,best⟩:=exists_min_image G (fun p => ∑ i, w p i)
    ⟨1,(good _).mpr fun _ => rfl⟩
  have g:=(good _).mp hp
  refine ⟨p,g,?_⟩
  intro i j ij e hit
  by_contra miss
  let q:=p * Equiv.swap i j
  have hq:q∈G:= by
    refine (good _).mpr fun k => ?_
    rw [show q k=p (Equiv.swap i j k) from rfl,g]
    by_cases ki:k=i
    · subst k; rw [Equiv.swap_apply_left,e]
    by_cases kj:k=j
    · subst k; rw [Equiv.swap_apply_right,e]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have cut:=best q hq
  have mj:j∈univ.erase i:=mem_erase.mpr ⟨(ne_of_lt ij).symm,mem_univ _⟩
  have same:∑ k∈(univ.erase i).erase j, w q k =
      ∑ k∈(univ.erase i).erase j, w p k:= by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,r⟩:=mem_erase.mp hk
    simp [q,w,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp r).1 kj]
  rw [←sum_erase_add _ (w p) (mem_univ i),←sum_erase_add _ (w q) (mem_univ i),
    ←sum_erase_add _ (w p) mj,←sum_erase_add _ (w q) mj,same] at cut
  simp [w,q,hit,miss] at cut
  exact (not_le_of_gt (show i.val < j.val from ij)) cut

/-- Labels are slots. The new permutation fixes the old columns and the
chosen pivot, and sorts its hits inside every remaining incidence class. -/
theorem relabel (A:M) (p:Equiv.Perm V) (D:Finset V) (v:V):
    ∃ q:Equiv.Perm V, q v=p v ∧
    (∀ k∈D, q k=p k∧∀ i, A (q k) (q i)=A (p k) (p i)) ∧
    ∀ i j, i∉insert v D→j∉insert v D→i < j →
      (∀ k∈D, A (p k) (p i)=A (p k) (p j)) →
      A (q v) (q j)=1→A (q v) (q i)=1:= by
  let C (i:V):=(if i∈insert v D then some i else none,
    fun k:D => A (p k) (p i))
  obtain ⟨r,g,m⟩:=prefixes C (univ.filter fun i => A (p v) (p i)=1)
  have fixed (k:V) (hk:k∈insert v D):r k=k:= by
    have e:=congrArg Prod.fst (g k)
    by_cases h:r k∈insert v D <;> simp [C,hk,h] at e
    exact e
  have rv:=fixed v (mem_insert_self _ _)
  refine ⟨p*r,congrArg p rv,fun k hk => ?_,?_⟩
  · have eq:=congrArg p (fixed k (mem_insert_of_mem hk))
    refine ⟨eq,fun i => ?_⟩
    rw [show (p*r) k=p k from eq]
    exact congrFun (congrArg Prod.snd (g i)) ⟨k,hk⟩
  intro i j ni nj ij old
  have eq:C i=C j:=Prod.ext (by simp [C,ni,nj]) (funext fun k => old k k.2)
  simpa [rv] using m i j ij eq
