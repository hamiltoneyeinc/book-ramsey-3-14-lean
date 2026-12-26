module
public import LeapsInBounds.Proofs.B314.Base
@[expose] public section
/- Restriction of BookRamseyMore.Embeddings, FlagSums and Atlas to the
extension maps needed for the marked counts. -/
open Finset
open LeapsInBounds.Proofs.B314.Base
namespace LeapsInBounds.Proofs.B314.Flags

abbrev Mat (t : ℕ) := Fin t → Fin t → ℤ

def cell (x i : ℕ) : ℤ := ((x / 2^i % 2 : ℕ) : ℤ)
def encode : (t : ℕ) → (Fin t → ℤ) → ℕ
  | 0,_ => 0
  | t+1,f => (f 0).toNat + 2 * encode t (fun i => f i.succ)

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

theorem cell_succ (x i : ℕ) : cell x (i+1) = cell (x/2) i := by
  unfold cell
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem encode_spec {f : Fin t → ℤ} (h : ∀ i, f i = 0 ∨ f i = 1) :
    encode t f < 2^t ∧ ∀ i : Fin t, cell (encode t f) i = f i := by
  induction t with
  | zero => exact ⟨by simp [encode],fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨lim,e⟩ := ih (f:=fun i => f i.succ) fun i => h i.succ
    have val := h 0
    rw [encode]
    refine ⟨by rw [pow_succ]; omega,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.val_zero,cell,pow_zero,Nat.div_one]; omega
    | succ i =>
      rw [Fin.val_succ,cell_succ,show ((f 0).toNat + 2*encode t (fun i => f i.succ))/2 =
          encode t (fun i => f i.succ) by omega]
      exact e i

theorem encode_cell {x : ℕ} (h : x < 2^t) :
    encode t (fun i => cell x i.val) = x := by
  induction t generalizing x with
  | zero => simp [encode] at *; omega
  | succ t ih =>
    rw [pow_succ] at h
    simp only [encode,Fin.val_succ,cell_succ,ih (x:=x/2) (by omega),Fin.val_zero]
    unfold cell
    simp only [pow_zero,Nat.div_one,Int.toNat_natCast]
    omega

def ins (H : Mat t) (m : ℕ) : Mat (t+1) :=
  Fin.cons (Fin.cons 0 (fun j => cell m j.val))
    (fun i => Fin.cons (cell m i.val) (H i))

def extend (x : Fin N) (u : Fin t → Fin N) : Fin (t+1) → Fin N := Fin.cons x u

def Fits (A : Mat N) (H : Mat t) (u : Fin t → Fin N) : Prop :=
  Function.Injective u ∧ ∀ i j, A (u i) (u j) = H i j

def spare (u : Fin t → Fin N) := univ \ univ.image u
def mask (A : Mat N) (u : Fin t → Fin N) (x : Fin N) := encode t (fun i => A x (u i))

theorem spare_mem {x : Fin N} {u : Fin t → Fin N} :
    x ∈ spare u ↔ x ∉ Set.range u := by simp [spare, Set.mem_range]

theorem spare_card {u : Fin t → Fin N} (h : Function.Injective u) :
    ((spare u).card:ℤ) = (N:ℤ)-t := by
  have sz : t ≤ N := by simpa using Fintype.card_le_of_injective u h
  simp only [spare,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ h,card_univ,
    Fintype.card_fin]
  omega

theorem spare_cons (u : Fin t → Fin N) (x : Fin N) : spare (extend x u) = (spare u).erase x := by
  ext y
  simp only [spare_mem,mem_erase,Set.mem_range,not_exists]
  constructor
  · intro e
    exact ⟨fun z => e 0 (by simp [extend,z]),fun i hi => e i.succ (by simpa [extend] using hi)⟩
  · rintro ⟨ne,h⟩ i
    cases i using Fin.cases with
    | zero => simpa [extend] using Ne.symm ne
    | succ i => simpa [extend] using h i

theorem mask_spec (h : Avoiding r b A) (u : Fin t → Fin N) (x : Fin N) :
    mask A u x < 2^t ∧ ∀ i : Fin t, cell (mask A u x) i = A x (u i) :=
  encode_spec (f:=fun i => A x (u i)) (fun i => h.binary x (u i))

theorem mask_cons (h : Avoiding r b A) (u : Fin t → Fin N) (x y : Fin N) :
    mask A (extend x u) y / 2 = mask A u y := by
  have e := h.binary y x
  simp only [mask, encode,extend,Fin.cons_zero,Fin.cons_succ]
  omega

theorem fits_ins (h : Avoiding r b A) (H : Mat t) (u : Fin t → Fin N)
    (x : Fin N) (m : ℕ) (hm : m < 2^t) :
    Fits A (ins H m) (extend x u) ↔ Fits A H u ∧ x ∈ spare u ∧ mask A u x = m := by
  simp only [Fits,extend,Fin.cons_injective_iff,spare_mem]
  constructor
  · rintro ⟨⟨hx,hu⟩,e⟩
    refine ⟨⟨hu,fun i j => ?_⟩,hx,?_⟩
    · simpa [ins] using e i.succ j.succ
    · have eq (i : Fin t) : A x (u i) = cell m i := by simpa [ins] using e 0 i.succ
      simp only [mask,eq,encode_cell hm]
  · rintro ⟨⟨hu,e⟩,hx,rfl⟩
    refine ⟨⟨hx,hu⟩,fun i j => ?_⟩
    have he := (mask_spec h u x).2
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [ins,h.loopless,e,he]
    rw [h.symm]

open scoped Classical in
noncomputable def select (A : Mat N) (H : Mat t) (f : (Fin t → Fin N) → ℤ) : ℤ :=
  ∑ u, if Fits A H u then f u else 0

noncomputable def count (A : Mat N) (H : Mat t) : ℤ := select A H (fun _ => 1)

theorem select_nn {H : Mat t} {f : (Fin t → Fin N) → ℤ}
    (h : ∀ u, Fits A H u → 0 ≤ f u) : 0 ≤ select A H f := by
  unfold select
  exact sum_nonneg fun u _ => by split <;> simp_all

theorem rename {H K : Mat t} (p : Fin t → Fin t) (hp : Function.Injective p)
    (e : ∀ i j, H (p i) (p j) = K i j) : count A H = count A K := by
  classical
  have bp := (Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,rfl⟩
  let eqv := Equiv.ofBijective p bp
  unfold count select
  refine Fintype.sum_equiv (Equiv.arrowCongr eqv.symm (Equiv.refl _)) _ _ ?_
  intro u
  have spec : Fits A H u ↔ Fits A K (u ∘ p) := by
    constructor
    · rintro ⟨inj,he⟩
      exact ⟨inj.comp hp,fun i j => (he _ _).trans (e i j)⟩
    · rintro ⟨inj,hk⟩
      constructor
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact fun a => congrArg p (inj (a : (u ∘ p) i = (u ∘ p) j))
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact (hk i j).trans (e i j).symm
  rw [if_congr spec rfl rfl]
  rfl

theorem expand (h : Avoiding r b A) (H : Mat t)
    (f : ℕ → (Fin (t+1) → Fin N) → ℤ) :
    (∑ m ∈ range (2^t), select A (ins H m) (f m)) =
      select A H fun u => ∑ x ∈ spare u, f (mask A u x) (extend x u) := by
  classical
  unfold select
  rw [sum_comm, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin N)),
    Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro u _
  change (∑ x, ∑ m ∈ range (2^t), if Fits A (ins H m) (extend x u) then f m (extend x u) else 0) = _
  have step : (if Fits A H u then ∑ x ∈ spare u, f (mask A u x) (extend x u) else 0) =
      ∑ x, if Fits A H u ∧ x ∈ spare u then f (mask A u x) (extend x u) else 0 := by
    by_cases ok : Fits A H u
    · simp [ok]
    simp [ok]
  rw [step]
  refine sum_congr rfl fun x _ => ?_
  have hm := (mask_spec h u x).1
  change (∑ m ∈ range (2^t), if Fits A (ins H m) (extend x u) then f m (extend x u) else 0) = _
  rw [sum_eq_single (mask A u x)]
  · rw [fits_ins h H u x _ hm]
    simp
  · intro j hj ne
    rw [fits_ins h H u x j (mem_range.mp hj)]
    simp [Ne.symm ne]
  · simp [hm]

end LeapsInBounds.Proofs.B314.Flags
namespace LeapsInBounds.Proofs.B314.Flags

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

def hit (c x y : ℤ) := if c = 1 then x*y else (1-x)*(1-y)

def inside (H : Mat t) (i j : Fin t) :=
  ∑ k, if k=i ∨ k=j then 0 else hit (H i j) (H i k) (H j k)

def slack (r b : ℤ) (H : Mat t) (i j : Fin t) :=
  (if H i j = 1 then r else b) - inside H i j

theorem remaining (h : Avoiding r b A) {H : Mat t} {u : Fin t → Fin N}
    (hu : Fits A H u) {i j : Fin t} (ne : i ≠ j) :
    (∑ x ∈ spare u, hit (H i j) (cell (mask A u x) i) (cell (mask A u x) j)) ≤
      slack r b H i j := by
  let f (x : Fin N) := if x = u i ∨ x = u j then (0:ℤ) else hit (H i j) (A (u i) x) (A (u j) x)
  have pt : (∑ x, f x) ≤ if H i j = 1 then r else b := by
    have e := hu.2 i j
    rcases h.binary (u i) (u j) with c|c
    · rw [← e,c,ite_eq_right (by decide : (0:ℤ) ≠ 1)]
      refine le_trans (le_of_eq ?_) (h.blue_cap _ _ (hu.1.ne ne) c)
      refine sum_congr rfl fun x _ => ?_
      by_cases p : x=u i
      · subst x; simp [f,blueAdj]
      by_cases q : x=u j
      · subst x; simp [f,blueAdj]
      simp [f,hit,blueAdj,p,q,Ne.symm p,h.symm x (u j),←e,c]
    rw [←e,c,ite_eq_left rfl]
    refine le_trans (le_of_eq ?_) (h.red_cap _ _ c)
    refine sum_congr rfl fun x _ => ?_
    by_cases p : x=u i
    · subst x; simp [f,h.loopless]
    by_cases q : x=u j
    · subst x; simp [f,h.loopless]
    simp [f,hit,p,q,h.symm x (u j),←e,c]
  have old : ∑ x ∈ univ.image u, f x = inside H i j := by
    rw [sum_image hu.1.injOn]
    refine sum_congr rfl fun k _ => ?_
    simp only [f,hu.1.eq_iff,hu.2]
  have fresh (x) (hx : x ∈ spare u) : f x =
      hit (H i j) (cell (mask A u x) i) (cell (mask A u x) j) := by
    have t := spare_mem.mp hx
    have ni : x ≠ u i := fun e => t ⟨i,e.symm⟩
    have nj : x ≠ u j := fun e => t ⟨j,e.symm⟩
    simp [f,ni,nj,(mask_spec h u x).2,h.symm x (u i),h.symm x (u j)]
  have part : (∑ x ∈ spare u, f x) + ∑ x ∈ univ.image u, f x = ∑ x, f x :=
    sum_sdiff (subset_univ _)
  rw [old,sum_congr rfl fresh] at part
  unfold slack
  omega

def pageRow (N : ℕ) (r b : ℤ) (H : Mat t) (i j : Fin t) (x : ℕ) :=
  slack r b H i j - ((N:ℤ)-t)*hit (H i j) (cell x i) (cell x j)

theorem sum_square {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, (f i * f i + ((s.card:ℤ)-1)*f i * f j)) =
      ((s.card:ℤ)-1)*(∑ i ∈ s, f i)^2 := by
  have pt (i) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, (f i*f i + ((s.card:ℤ)-1)*f i*f j)) =
      ((s.card:ℤ)-1)*f i*(∑ j ∈ s, f j) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_erase_eq_sub hi]
    ring
  rw [sum_congr rfl pt,←sum_mul,←mul_sum]
  ring

def squareRow (N t : ℕ) (w : ℕ → ℤ) (i j : ℕ) :=
  w i * w i + ((N:ℤ)-t-1)*w i*w j

end LeapsInBounds.Proofs.B314.Flags
namespace LeapsInBounds.Proofs.B314.Flags

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

def loop (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => loop f n && f n

theorem loop_get {f : ℕ → Bool} {n : ℕ} (h : loop f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|a
    · exact ih h.1 a
    exact a.symm ▸ h.2

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_range (f : ℕ → ℤ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [total,sum_range_succ, *]

def atBit (t z i j : ℕ) := cell z (i*t+j)
def matrix (t z : ℕ) : Mat t := fun i j => atBit t z i j
def raw (t z m i j : ℕ) : ℤ :=
  if i = 0 then if j = 0 then 0 else cell m (j-1)
  else if j = 0 then cell m (i-1) else atBit t z (i-1) (j-1)

theorem raw_eq (z m : ℕ) (i j : Fin (t+1)) :
    raw t z m i j = ins (matrix t z) m i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [raw,ins,matrix]

def spill (t z m i j : ℕ) :=
  total (fun k => raw t z m i k * raw t z m j k) (t+1)

theorem spill_eq (z m : ℕ) (i j : Fin (t+1)) :
    spill t z m i j = ∑ k : Fin (t+1),
      ins (matrix t z) m i k * ins (matrix t z) m j k := by
  rw [spill,total_range, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by rw [raw_eq,raw_eq]

theorem overflow (h : Avoiding r b A) {z m : ℕ} {i j : Fin (t+1)}
    (red : raw t z m i j = 1) (bad : r < spill t z m i j) :
    count A (ins (matrix t z) m) = 0 := by
  rw [raw_eq] at red
  rw [spill_eq] at bad
  apply sum_eq_zero
  intro u _
  split
  · next hu =>
    let f := fun x => A (u i) x * A (u j) x
    have ub := h.red_cap (u i) (u j) ((hu.2 _ _).trans red)
    rw [show common A (u i) (u j) = ∑ z, A (u i) z * A (u j) z from
      Finset.sum_congr rfl fun z _ => by rw [h.symm z (u j)]] at ub
    have sub : ∑ x ∈ univ.image u, f x ≤ r := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) ub
      intro x _ _
      unfold f
      rcases h.binary (u i) x with e|e <;> rcases h.binary (u j) x with p|p <;> simp [e,p]
    rw [sum_image hu.1.injOn] at sub
    simp only [f,hu.2] at sub
    omega
  rfl

def digit (p i : ℕ) := p / 16^i % 16

def isoTest (t z m w p : ℕ) :=
  loop (fun i => decide (digit p i < t+1) &&
    loop (fun j => decide (digit p i = digit p j → i = j) &&
      decide (raw t z m (digit p i) (digit p j) = atBit (t+1) w i j)) (t+1)) (t+1)

structure Iso (t z m w p : ℕ) : Prop where
  bounded : ∀ i : Fin (t+1), digit p i < t+1
  inj : ∀ i j : Fin (t+1), digit p i = digit p j → i = j
  eq : ∀ i j : Fin (t+1), raw t z m (digit p i) (digit p j) = atBit (t+1) w i j

theorem iso_ok {z m w p : ℕ} (h : isoTest t z m w p = true) : Iso t z m w p := by
  have a (i : Fin (t+1)) := (Bool.and_eq_true _ _).mp (loop_get h i.isLt)
  have l (i j : Fin (t+1)) := (Bool.and_eq_true _ _).mp (loop_get (a i).2 j.isLt)
  exact ⟨fun i => of_decide_eq_true (a i).1,
    fun i j e => Fin.ext (of_decide_eq_true (l i j).1 e),
    fun i j => of_decide_eq_true (l i j).2⟩

variable {z m w p : ℕ}

def Iso.perm (e : Iso t z m w p) (i : Fin (t+1)) : Fin (t+1) :=
  ⟨digit p i,e.bounded i⟩

theorem Iso.reorder (e : Iso t z m w p) : count A (ins (matrix t z) m) = count A (matrix (t+1) w) := by
  refine rename e.perm (fun i j eq => e.inj i j (congrArg Fin.val eq)) ?_
  intro i j
  rw [← raw_eq]
  exact e.eq i j

def shuffle (len p y : ℕ) := encode len (fun i => cell y (digit p i.val))

theorem shuffle_spec (len p y : ℕ) :
    shuffle len p y < 2^len ∧ ∀ i : Fin len, cell (shuffle len p y) i = cell y (digit p i) := by
  apply encode_spec (f:=fun i => cell y (digit p i))
  intro i
  unfold cell
  omega

/-- Zero in the low 16 bits denotes an impossible extension. Positive
indices are one-based. The other bits encode a permutation or a witness. -/
def index (q : ℕ) := q % 65536
def permCode (q : ℕ) := q / 65536
def get (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def target (ys : List ℕ) (q : ℕ) := get ys (index q-1)
def move (es : List (List ℕ)) (i x : ℕ) := get (es[i]?.getD []) x

def test (t : ℕ) (r : ℤ) (z m : ℕ) (ys : List ℕ) (q : ℕ) : Bool :=
  let p := permCode q
  if index q = 0 then
    let i := digit p 0
    let j := digit p 1
    decide (i < t+1 ∧ j < t+1 ∧ raw t z m i j = 1 ∧ r < spill t z m i j)
  else decide (index q ≤ ys.length) && isoTest t z m (target ys q) p

noncomputable def freq (A : Mat N) (t : ℕ) (ys : List ℕ) (id : ℕ) : ℤ :=
  if id = 0 then 0 else count A (matrix t (get ys (id-1)))

def rowCheck (t : ℕ) (r : ℤ) (z : ℕ) (ys es : List ℕ) :=
  loop (fun m => test t r z m ys (get es m)) (2^t)

def valid (t : ℕ) (r : ℤ) (xs ys : List ℕ) (es : List (List ℕ)) :=
  ∀ i, i < xs.length → ∀ x, x < 2^t → test t r (get xs i) x ys (move es i x) = true

theorem test_eq (h : Avoiding r b A) {ys : List ℕ} {q : ℕ}
    (ok : test t r z m ys q = true) :
    index q ≤ ys.length ∧ count A (ins (matrix t z) m) = freq A (t+1) ys (index q) := by
  unfold test at ok
  by_cases e : index q = 0
  · simp only [e,ite_true,decide_eq_true_eq] at ok
    obtain ⟨a,u,d,g⟩ := ok
    refine ⟨by omega,?_⟩
    rw [freq,ite_eq_left e]
    exact overflow h (i:=⟨_,a⟩) (j:=⟨_,u⟩) d g
  simp only [ite_eq_right e,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,by rw [freq,ite_eq_right e]; exact (iso_ok ok.2).reorder⟩

def levelCheck (t : ℕ) (r : ℤ) (xs ys : List ℕ) (es : List (List ℕ)) (start len : ℕ) :=
  loop (fun j => rowCheck t r (get xs (start+j)) ys (es[start+j]?.getD [])) len

theorem levelCheck_use {xs ys : List ℕ} {es : List (List ℕ)} {start len : ℕ}
    (ok : levelCheck t r xs ys es start len = true) {i : ℕ} (lo : start ≤ i)
    (hi : i < start+len) {x : ℕ} (hx : x < 2^t) :
    test t r (get xs i) x ys (move es i x) = true := by
  have a := loop_get ok (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le lo] at a
  exact loop_get a hx

theorem count_zero_next (h : Avoiding r b A) {H : Mat t} (e : count A H = 0) (x : ℕ)
    (hx : x < 2^t) : count A (ins H x) = 0 := by
  classical
  have fail (u) (hu : Fits A H u) : False := by
    have eq : (if Fits A H u then (1:ℤ) else 0) ≤ count A H :=
      single_le_sum (f:=fun v => if Fits A H v then (1:ℤ) else 0)
        (fun v _ => by split <;> decide) (mem_univ u)
    rw [ite_eq_left hu,e] at eq
    omega
  apply sum_eq_zero
  intro u _
  split
  · next hu =>
    let v : Fin t → Fin N := fun i => u i.succ
    have decomp : extend (u 0) v = u := by
      funext i
      cases i using Fin.cases <;> simp [v,extend]
    have hfit : Fits A (ins H x) (extend (u 0) v) := decomp.symm ▸ hu
    exact (fail v ((fits_ins h H v (u 0) x hx).mp hfit).1).elim
  rfl

end LeapsInBounds.Proofs.B314.Flags
