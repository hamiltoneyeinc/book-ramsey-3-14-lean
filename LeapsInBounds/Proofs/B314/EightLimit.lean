module
public import LeapsInBounds.Proofs.B314.EightContacts

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile
set_option maxHeartbeats 1500000

variable {A:M} {p a:V} {f:ℕ→V} {x:V→ℕ} {l:List V}
  (h:Avoid A) (w:Profile A p f 8 x) (o:Order (blueNeighbors A p) l) (r:l.map x=a8)

include h w o r
def test (i j t u z v k g:ℕ) :=
  lone t && lone u && lone z && lone v && t != u && mass 8 z == 3 && mass 8 v == 3 &&
  meets i t z && meets i t v && meets j u z && meets j u v &&
  prices t u z v k && prices t u v z g

theorem exclude {i j t u z v k g:ℕ} (ok:test i j t u z v k g) (ha:a∈blueNeighbors A p)
    (ta:x a=t) : deg A a≤11:=by
  by_contra! big
  have:= (ranges h).high a
  have d:deg A a=12:=by omega
  simp only [test,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨la,lb⟩,lz⟩,lv⟩,ne⟩,mz⟩,mv⟩,az⟩,av⟩,bz⟩,bv⟩,c⟩,c'⟩:=ok
  obtain ⟨a',_,a1,ua⟩:=pick o r la
  obtain ⟨b,hb,b1,ub⟩:=pick o r lb
  obtain ⟨y,hy,y1,uy⟩:=pick o r lz
  obtain ⟨s,hs,s1,us⟩:=pick o r lv
  obtain rfl:=ua a ha (ta.trans a1.symm)
  subst t u z v
  obtain ⟨ay,ry⟩:=contact h w o r ha hy uy az
  obtain ⟨as',rs⟩:=contact h w o r ha hs us av
  have by':=(contact h w o r hb hy uy bz).1
  have bs:=(contact h w o r hb hs us bv).1
  obtain ⟨dy,sy⟩:=ry d
  obtain ⟨ds,ss⟩:=rs d
  have cy:=bound h w o r ha hb hy hs ua ub us ay by' c
  have cs:=bound h w o r ha hb hs hy ua ub uy as' bs c'
  have j' : i<8 ∧ mark 8 (x a) i ∧ mass 8 (x a)=4:=by
    simp only [meets,linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at az
    exact ⟨az.1.1.1.1,az.1.1.1.2,az.1.1.2.1⟩
  obtain ⟨m,n⟩:=atMark h w ha j'.1 j'.2.1
  have a5:=(w.tight h _ _ ha m n).2.1
  have line (q:V) (hq:q∈outside A p f 8):
      (2-A y s)*A q a + A q y + A q s ≤ 2 - A y s := by
    have:=sy q hq
    have:=ss q hq
    have:=h.binary q a
    have:=h.binary q y
    have:=h.binary q s
    have:=h.binary y s
    rcases h.binary y s with z|z <;> rw [z]
    · omega
    by_contra! e
    have sub:=mem_redNeighbors.mp (mem_sdiff.mp hq).1
    have neq:a≠b:=fun e => ne (congrArg x e)
    have f:=twoPages h (show A y s=1 by omega) (rev h ay) (rev h as') (rev h by') (rev h bs) neq
    rcases onlyPages h f (rev h ay) (rev h as') (rev h by') (rev h bs) neq
      (rev h (show A q y=1 by omega)) (rev h (show A q s=1 by omega)) with rfl|rfl
    · exact zero_ne_one ((mem_blueNeighbors.mp ha).2.symm.trans sub)
    exact zero_ne_one ((mem_blueNeighbors.mp hb).2.symm.trans sub)
  have both:=sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,outsideSize h w] at both
  rw [eq_sub_of_add_eq (spareMass h w ha),eq_sub_of_add_eq (spareMass h w hy),
    eq_sub_of_add_eq (spareMass h w hs)] at both
  rw [h.symm s y] at cs
  rcases h.binary y s with z|z <;> rw [z] at both <;> omega


theorem noHigh (ha:a∈blueNeighbors A p) (e:x a∈[51,102,204,153]):deg A a≤11:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with m|m|m|m
  · exact exclude h w o r (show test 0 1 51 102 73 148 227 62 by decide +kernel) ha m
  · exact exclude h w o r (show test 1 0 102 51 73 148 227 62 by decide +kernel) ha m
  · exact exclude h w o r (show test 2 3 204 153 37 82 143 248 by decide +kernel) ha m
  exact exclude h w o r (show test 3 2 153 204 37 82 143 248 by decide +kernel) ha m
