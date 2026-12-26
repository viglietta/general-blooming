import IntegerTriangleFileHeight
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Transfer
open SaddleShell (Point Placement sqDist)
open Blade.Joint (Corner)
open SaddleMount.ExplicitNormal
open SaddleMount.EffectivePlane (lift)
open Development Development.Reader
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

abbrev Matrix3 := V × V × V

def basis : Corner → V
  | .apex => (1,0,0)
  | .lo => (0,1,0)
  | .hi => (0,0,1)

def applyM (x : V) (m : Matrix3) : V :=
  x.1 • m.1 + x.2.1 • m.2.1 + x.2.2 • m.2.2

def tuple (g : Corner → V) : Matrix3 := (g .apex,g .lo,g .hi)

def expand (f : Corner → Point) (x : V) : Point :=
  (x.1:ℝ) • f .apex + (x.2.1:ℝ) • f .lo + (x.2.2:ℝ) • f .hi

def column (upper lower : Twist) (u v : Page) (i : Corner) : V :=
  match lower.symm i with
  | .apex => a u v • basis (upper .apex) + b u v • basis (upper .lo) +
      (1 - a u v - b u v) • basis (upper .hi)
  | .lo => basis (upper .lo)
  | .hi => basis (upper .hi)

def transition (upper lower : Twist) (u v : Page) := tuple (column upper lower u v)

def view (U : Placement) (f : Face) (i : Corner) := U.f (i.get f)

theorem expands (g : Corner → Point) (i : Corner) : expand g (basis i) = g i := by
  cases i <;> simp [basis,expand]

theorem distributes (g : Corner → Point) (x y z : V) (r s t : ℚ) :
    expand g (r • x + s • y + t • z) =
      (r:ℝ) • expand g x + (s:ℝ) • expand g y + (t:ℝ) • expand g z := by
  simp only [expand,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Rat.cast_add,Rat.cast_mul,smul_add,add_smul,smul_smul]
  abel

theorem lift_apply (m : Corner → V) (x : V) :
    lift (applyM x (tuple m)) = expand (lift ∘ m) x := by
  ext <;> simp [applyM,tuple,expand,lift]

theorem apply_basis (m : Corner → V) (i : Corner) :
    applyM (basis i) (tuple m) = m i := by
  cases i <;> simp [applyM,tuple,basis]

theorem step_correct {g h : Corner → Point} {m : Corner → V}
    (e : ∀ i, expand g (m i) = h i) (x : V) :
    expand g (applyM x (tuple m)) = expand h x := by
  rw [applyM,tuple,distributes]
  simp only [e]
  rfl

theorem column_correct (f g : Face) (upper lower : Twist) {u v : Page}
    (j : Development.Joint (sort upper f) (sort lower g))
    (pu : u.Reads (sort upper f)) (pv : v.Reads (sort lower g))
    (P : Placement) (c : Corner) :
    expand (view P f) (column upper lower u v c) = P.f (j.placement.f (c.get g)) := by
  obtain ⟨c,rfl⟩ := lower.surjective c
  have h (d : Corner) : P.f (j.placement.f ((lower d).get g)) =
      (d.get (Crossing.transport P j.result)) := by
    rw [← get_sort]
    cases d <;> rfl
  rw [h,column,Equiv.symm_apply_apply]
  cases c with
  | apex =>
    change expand (view P f) _ = P.f j.result.apex
    rw [corner_formula j pu pv,← Crossing.placed]
    simp only [distributes,expands,weights,Rat.cast_sub,Rat.cast_one]
    rfl
  | lo =>
    change expand _ (basis (upper .lo)) = P.f j.result.lo
    rw [expands,j.shared.1]
    rfl
  | hi =>
    change expand _ (basis (upper .hi)) = P.f j.result.hi
    rw [expands,j.shared.2]
    rfl

theorem matrix_correct (f g : Face) (upper lower : Twist) {u v : Page}
    (j : Development.Joint (sort upper f) (sort lower g))
    (pu : u.Reads (sort upper f)) (pv : v.Reads (sort lower g))
    (P : Placement) (x : V) :
    expand (view P f) (applyM x (transition upper lower u v)) =
      expand (fun i => P.f (j.placement.f (i.get g))) x :=
  step_correct (column_correct f g upper lower j pu pv P) x

end TriangleTree.Book.Jacket.Repaired.Transfer
end
