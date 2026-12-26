module
public import LeapsInBounds.Proofs.B314.CoreEval
public import LeapsInBounds.Proofs.B314.Tight
public import LeapsInBounds.Proofs.B314.Wide
public import LeapsInBounds.Proofs.B314.TightProof
public import LeapsInBounds.Proofs.B314.WideProof
public import LeapsInBounds.Proofs.B314.Phase11Ranks
import all LeapsInBounds.Proofs.B314.CoreEval
import all LeapsInBounds.Proofs.B314.Search
import all LeapsInBounds.Proofs.B314.Sparse
import all LeapsInBounds.Proofs.B314.Tight
import all LeapsInBounds.Proofs.B314.Wide
import all LeapsInBounds.Proofs.B314.WideRun
import all LeapsInBounds.Proofs.B314.EightBoard

@[expose] public section
namespace LeapsInBounds.Proofs.B314.CoreBridge
open Search Triangle.Star
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem keys : CoreEval.keys = Triangle.keys := rfl
theorem seed : CoreEval.seed = Search.seed := rfl
theorem band : CoreEval.band = Triangle.band := rfl

def grid (g : CoreEval.Eight.Board) : Eight.Board := ⟨g.R,g.B⟩
def caps (c : CoreEval.Eight.Cover) : Eight.Cover := ⟨c.area,c.twice,c.cost,c.clash⟩

theorem load (s : Board) : grid (CoreEval.Sparse.load s) = Sparse.load s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨i,x⟩
    rw [Sparse.load, ← ih]
    rfl

theorem cover (g : CoreEval.Eight.Board) (r n z : Nat) :
    caps (CoreEval.Eight.cover g r n z) = Eight.cover (grid g) r n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [CoreEval.Eight.cover, Eight.cover, ← ih]
    simp only [apply_ite caps]
    rfl

theorem bound (g : CoreEval.Eight.Board) (i m n : Nat) (c : CoreEval.Eight.Cover) :
    (CoreEval.Eight.boundRow g i m n c).map grid =
      Eight.boundRow (grid g) i m n (caps c) := by
  unfold CoreEval.Eight.boundRow Eight.boundRow
  simp only [apply_ite (Option.map grid)]
  rfl

theorem row (g : CoreEval.Eight.Board) (i j z : Nat) :
    (CoreEval.Eight.stepRow g i j z).map grid = Eight.stepRow (grid g) i j z := by
  unfold CoreEval.Eight.stepRow Eight.stepRow
  simp only [apply_ite (Option.map grid),bound,cover]
  rfl

theorem mark (n : Nat) (s : Board) (g : CoreEval.Eight.Board) (p : Page) :
    (CoreEval.Tight.mark n s g p).map grid = Tight.mark n s (grid g) p := by
  rcases p with ⟨a,b,c⟩
  unfold CoreEval.Tight.mark Tight.mark
  simp only [apply_ite (Option.map grid)]
  rfl

theorem infer (n : Nat) (s : Board) (g : CoreEval.Eight.Board) (d : Nat) :
    (CoreEval.Tight.infer n s g d).map grid = Tight.infer n s (grid g) d := by
  unfold CoreEval.Tight.infer Tight.infer
  rw [show CoreEval.Tight.face = Tight.face from rfl]
  split
  · cases Tight.face s (d/4096)
    · rfl
    · exact mark ..
  · exact row ..

theorem propagate (n : Nat) (s : Board) (m d : Nat) (g : CoreEval.Eight.Board) :
    (CoreEval.Tight.propagate n s m d g).map grid = Tight.propagate n s m d (grid g) := by
  induction m generalizing d g with
  | zero => rfl
  | succ m ih =>
    rw [CoreEval.Tight.propagate,Tight.propagate,← infer]
    cases CoreEval.Tight.infer n s g d with
    | none => rfl
    | some q => exact ih _ _

theorem start (n : Nat) (s : Board) (m d : Nat) :
    (CoreEval.Tight.propagate n s m d (CoreEval.Sparse.load s)).map grid =
    Tight.propagate n s m d (Sparse.load s) := by rw [propagate,load]

theorem joint : CoreEval.joint = Search.joint := by
  have h : CoreEval.under = Search.under := by
    funext xs
    induction xs with
    | nil => funext ys; cases ys <;> rfl
    | cons x xs ih =>
      funext ys
      cases ys with
      | nil => rfl
      | cons y ys => rw [CoreEval.under,under,ih]
  unfold CoreEval.joint Search.joint CoreEval.within
  rw [h]
  rfl

theorem enough : CoreEval.enough = Search.enough := by
  have h : CoreEval.cover = Search.cover := by
    funext i r s
    induction s with
    | nil => rfl
    | cons a s ih => funext f; rw [CoreEval.cover,Search.cover,ih]; rfl
  unfold CoreEval.enough Search.enough CoreEval.credit
  rw [h]
  rfl

theorem choices : CoreEval.choose = Search.choose := by
  have h : CoreEval.trim = Search.trim := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => funext m; rw [CoreEval.trim,trim,ih]
  funext cs
  induction cs with
  | nil => funext s k; rw [CoreEval.choose,choose,h]; rfl
  | cons c cs ih => funext s k; rw [CoreEval.choose,choose,ih]; rfl

theorem quota : CoreEval.quota = Search.quota := by
  unfold CoreEval.quota Search.quota
  rw [choices]
  rfl

theorem fill : CoreEval.Wide.fill = Wide.fill := by
  funext s i cs
  induction cs with
  | nil => funext r f; rw [CoreEval.Wide.fill,Wide.fill,quota]; rfl
  | cons c cs ih =>
    funext r f
    rw [CoreEval.Wide.fill,Wide.fill,ih,choices]
    rfl

theorem wideOrdinary (s : Board) (g : CoreEval.Eight.Board) (j : Nat) :
    CoreEval.Wide.ordinary s g j = Wide.ordinary s (grid g) j := by
  have h : CoreEval.Wide.place = Wide.place := by
    funext mask c cs
    induction cs with
    | nil => rfl
    | cons a cs ih => rw [CoreEval.Wide.place,Wide.place,ih]; rfl
  unfold CoreEval.Wide.ordinary Wide.ordinary CoreEval.Wide.order
  rw [fill,h]
  rfl

theorem ordinary (s : Board) (g : CoreEval.Eight.Board) (j : Nat) :
    CoreEval.Tight.ordinary s g j = Tight.ordinary s (grid g) j := by
  unfold CoreEval.Tight.ordinary Tight.ordinary
  rw [quota]
  rfl

theorem branch (s : Board) (g : CoreEval.Eight.Board) (j : Nat) (p : Page) :
    CoreEval.Tight.branch j s g p = Tight.branch j s (grid g) p := by
  unfold CoreEval.Tight.branch Tight.branch CoreEval.domains
  rw [quota]
  rfl

theorem step (k op z m d : Nat) (s : Board) :
    CoreEval.Tight.step k op z m d s = Tight.step k op z m d s := by
  unfold CoreEval.Tight.step Tight.step
  dsimp only
  rw [← start,band,show CoreEval.Tight.face = Tight.face from rfl]
  cases Tight.face s z <;>
    cases CoreEval.Tight.propagate (Triangle.band k).toNat s m d (CoreEval.Sparse.load s) <;>
    simp only [Option.map_none,Option.map_some,joint,enough,ordinary,branch] <;> rfl

theorem wideStep (k op z m d : Nat) (s : Board) :
    CoreEval.Wide.step k op z m d s = Wide.step k op z m d s := by
  unfold CoreEval.Wide.step Wide.step
  rw [← start,band,step]
  cases CoreEval.Tight.propagate (Triangle.band k).toNat s m d (CoreEval.Sparse.load s) <;>
    simp only [Option.map_none,Option.map_some,wideOrdinary]

theorem advance : CoreEval.advance = Tight.advance := by
  funext k n d ts
  induction n generalizing d ts with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      unfold CoreEval.advance at *
      rw [CoreEval.Tight.advance,Tight.advance]
      simp only [step,ih]
      rfl

theorem wideAdvance : CoreEval.wideAdvance = Wide.advance := by
  funext k n d ts
  induction n generalizing d ts with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      unfold CoreEval.wideAdvance at *
      rw [CoreEval.Wide.advance,Wide.advance]
      simp only [wideStep,ih]
      rfl

variable {k n d : Nat} {p q : List Board}

theorem back (e : CoreEval.advance k n d p = q) : Dead k q → Dead k p := by
  rw [advance] at e
  exact Tight.undo e

theorem wideBack (e : CoreEval.wideAdvance k n d p = q) : Dead k q → Dead k p := by
  rw [wideAdvance] at e
  exact Wide.undo e

theorem lift (a : Dead k q → Dead k p) (tail : List Board) :
    Dead k (q ++ tail) → Dead k (p ++ tail) := by
  intro h s hs
  rcases List.mem_append.mp hs with hp | ht
  · exact a (fun t m => h t (List.mem_append_left _ m)) s hp
  · exact h s (List.mem_append_right _ ht)

theorem chain {r : List Board} (a : Dead k q → Dead k p) (b : Dead k r → Dead k q) :
    Dead k r → Dead k p := fun h => a (b h)

theorem left {r t : List Board} (j : Nat) (a : Dead k q → Dead k p)
    (b : Dead k t → Dead k r) (e : q ++ r.drop j = r) :
    Dead k t → Dead k (p ++ r.drop j) :=
  chain (lift a (r.drop j)) (e.symm ▸ b : Dead k t → Dead k (q ++ r.drop j))

theorem right {r t : List Board} (j : Nat) (a : Dead k q → Dead k p)
    (b : Dead k t → Dead k r) (e : r ++ q.drop j = q) :
    Dead k (t ++ q.drop j) → Dead k p :=
  chain a (fun h => e ▸ lift b (q.drop j) h)

theorem close (a : Dead k [] → Dead k [CoreEval.seed k]) : solved k := by
  rw [seed] at a
  exact solved_of_dead (a (fun _ m => nomatch m))
