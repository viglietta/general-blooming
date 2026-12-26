import CompileHull
namespace FiniteDrawing.Compile
open Sweep SaddleShell Occurrence
variable {V : Type}
abbrev Six (A : Type) := A → A → A → A → A → A → Prop
def bindSix (f : Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 →
    Block V 18) : QF V :=
  forallBlock (f (.slot 0,.slot 1,.slot 2) (.slot 3,.slot 4,.slot 5)
    (.slot 6,.slot 7,.slot 8) (.slot 9,.slot 10,.slot 11)
    (.slot 12,.slot 13,.slot 14) (.slot 15,.slot 16,.slot 17))

variable (z : V → ℝ)
theorem six_ok (f : Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 → Mark V 18 →
    Block V 18) (g : Six Point)
    (ok : ∀ w : Env 18, ∀ p q x y r s, let v := xyz (Line.ev z w)
      holds (Line.ev z w) (f p q x y r s) ↔ g (v p) (v q) (v x) (v y) (v r) (v s)) :
    holds (Poly.ev z) (bindSix f) ↔ ∀ p q x y r s, g p q x y r s := by
  rw [bindSix,forall_ok]
  simp only [ok,xyz,Line.slot_ev]
  constructor
  · intro h p q x y r s
    exact h ![p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2,x.1,x.2.1,x.2.2,y.1,y.2.1,y.2.2,
      r.1,r.2.1,r.2.2,s.1,s.2.1,s.2.2]
  exact fun h w => h _ _ _ _ _ _

variable (x : Binary.File)
abbrev Corners := ∀ i : Face x, Slot x i → Corn V
noncomputable def view (c : Corners (V:=V) x) : State x := fun i j => xyz (Poly.ev z) (c i j)
variable (a b y : Corners (V:=V) x)
def distinctAt (p : Mark V 18) (d : Face x) : Block V 18 :=
  allFin x.length fun i => if i = d then trueF else .neg (insideTest (a i) p)
def legalAt (r : ContactPolicy) (d e : Face x) (p q : Mark V 18) : Block V 18 :=
  match r with
  | .original => agree p q
  | .openFaces => imp (distinctAt x a p d) (imp (distinctAt x a q e)
      (if d = e then trueF else .bot))

@[simp] theorem distinct_ok (w : Env 18) (p : Mark V 18) (d : Face x) :
    holds (Line.ev z w) (distinctAt x a p d) ↔
      Occurrence.unique x (view z x a) (xyz (Line.ev z w) p) d := by
  rw [distinctAt,allFin_ok]
  apply forall_congr'
  intro i
  by_cases h : i = d <;> simp [h,trueF,inside,view]
  rfl
@[simp] theorem legal_ok (w : Env 18) (r : ContactPolicy) (d e : Face x) (p q : Mark V 18) :
    holds (Line.ev z w) (legalAt x a r d e p q) ↔
      policy x (view z x a) r d e (xyz (Line.ev z w) p) (xyz (Line.ev z w) q) := by
  cases r with
  | original => exact agree_ok _ _ _ _
  | openFaces => by_cases h : d = e <;> simp [legalAt,policy,h,trueF]

def rigidTest : QF V :=
  allFin x.length fun d => allFin (x.get d).length fun i =>
    allFin (x.get d).length fun j =>
      eq ((distance (y d i) (y d j)).sub (distance (a d i) (a d j)))

def equalTest : QF V :=
  allFin x.length fun d => allFin (x.get d).length fun i =>
    .both (eq ((y d i).1.sub (a d i).1)) (.both (eq ((y d i).2.1.sub (a d i).2.1))
      (eq ((y d i).2.2.sub (a d i).2.2)))

@[simp] theorem rigid_ok : holds (Poly.ev z) (rigidTest x a y) ↔
    Occurrence.Affine.congruent x (view z x a) (view z x y) := by
  simp [rigidTest,Occurrence.Affine.congruent,view,sub_eq_zero]
  rfl
@[simp] theorem equal_ok : holds (Poly.ev z) (equalTest x a y) ↔ view z x y = view z x a := by
  simp [equalTest,view,sub_eq_zero,funext_iff,Prod.ext_iff,xyz]
  rfl

def keepTest : QF V :=
  allFin x.length fun d => allFin x.length fun e => bindSix fun p _ u v t _ =>
    imp (graphTest (a d) (b d) p t) (imp (graphTest (a e) (b e) p t)
      (imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) p v) (agree u v))))
def safeTest (r : ContactPolicy) : QF V :=
  allFin x.length fun d => allFin x.length fun e => bindSix fun p q u _ _ _ =>
    imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) q u) (legalAt x a r d e p q))
def targetTest : QF V :=
  allFin x.length fun d => allFin x.length fun e => bindSix fun p q u v t s =>
    imp (graphTest (a d) (y d) p u) (imp (graphTest (a e) (y e) q v)
      (imp (graphTest (a d) (b d) p t) (imp (graphTest (a e) (b e) q s)
        (iffF (agree u v) (agree t s)))))

open Separation
@[simp] theorem keep_ok : holds (Poly.ev z) (keepTest x a b y) ↔
    Occurrence.Affine.keep x (view z x a) (view z x b) (view z x y) := by
  simp only [keepTest,allFin_ok,Occurrence.Affine.keep]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro e
  rw [six_ok z _ (fun p _ u v t _ =>
    Graph (view z x a d) (view z x b d) p t → Graph (view z x a e) (view z x b e) p t →
    Graph (view z x a d) (view z x y d) p u → Graph (view z x a e) (view z x y e) p v → u = v)
      (by intros; simp only [imp_ok,graph_ok,agree_ok]; rfl)]
  exact ⟨fun h p t a₁ a₂ u v => h p 0 u v t 0 a₁ a₂,fun h p _ u v t _ a₁ a₂ =>
    h p t a₁ a₂ u v⟩

@[simp] theorem safe_ok (r : ContactPolicy) : holds (Poly.ev z) (safeTest x a y r) ↔
    Occurrence.Affine.safe x (view z x a) (view z x y) r := by
  simp only [safeTest,allFin_ok,Occurrence.Affine.safe]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro e
  rw [six_ok z _ (fun p q u _ _ _ =>
    Graph (view z x a d) (view z x y d) p u → Graph (view z x a e) (view z x y e) q u →
    policy x (view z x a) r d e p q)
      (by intros; simp only [imp_ok,graph_ok,legal_ok]; rfl)]
  exact ⟨fun h p q u => h p q u 0 0 0,fun h p q u _ _ _ => h p q u⟩

@[simp] theorem target_ok : holds (Poly.ev z) (targetTest x a b y) ↔
    Occurrence.Affine.matchTarget x (view z x a) (view z x b) (view z x y) := by
  simp only [targetTest,allFin_ok,Occurrence.Affine.matchTarget]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro e
  rw [six_ok z _ (fun p q u v t s =>
    Graph (view z x a d) (view z x y d) p u → Graph (view z x a e) (view z x y e) q v →
    Graph (view z x a d) (view z x b d) p t → Graph (view z x a e) (view z x b e) q s →
    (u = v ↔ t = s))
      (by intros; simp only [imp_ok,graph_ok,iff_ok,agree_ok]; rfl)]
  exact ⟨fun h p q u v a₁ a₂ t s => h p q u v t s a₁ a₂,fun h p q u v t s a₁ a₂ =>
    h p q u v a₁ a₂ t s⟩

def stateTest (r : ContactPolicy) (s : Bool) : QF V :=
  .both (rigidTest x a b) (.both (rigidTest x a y)
    (if s then .either (equalTest x a y) (.both (keepTest x a b y)
      (.both (safeTest x a y r) (targetTest x a b y)))
     else .both (keepTest x a b y) (safeTest x a y r)))

theorem state_ok (r : ContactPolicy) (s : Bool) :
    holds (Poly.ev z) (stateTest x a b y r s) ↔
    Occurrence.Affine.test x r s (view z x a) (view z x b) (view z x y) := by
  cases s <;> simp only [stateTest,Occurrence.Affine.test,Bool.false_eq_true,ite_false,ite_true,
    both_ok,either_ok,rigid_ok,keep_ok,safe_ok,target_ok,equal_ok]

#print axioms state_ok
end FiniteDrawing.Compile
