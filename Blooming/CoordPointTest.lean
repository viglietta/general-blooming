import CoordOccurrences
import CoordSeparation
import CoordRegisters

noncomputable section
namespace FiniteDrawing.Occurrence
open SaddleShell FreeNet.Physical

variable (x : Binary.File)

def entry (d : Face x) (j : Slot x d) (rear : Bool) : Binary.Vec :=
  let v := (x.get d).get j
  if rear then v.2 else v.1

inductive Axis
  | x | y | z

def expr (d : Face x) (j : Slot x d) (t : Bool) : Axis → Formula
  | .x => (entry x d j t).1
  | .y => (entry x d j t).2.1
  | .z => (entry x d j t).2.2

abbrev Storage := ∀ d : Face x, ∀ j : Slot x d, ∀ t : Bool, ∀ k : Axis, Register.Box (expr x d j t k)

def constants : Storage x := fun d j t k => Register.values (expr x d j t k)
def gates (z : Storage x) :=
  ∀ d j t k, Register.fixed (expr x d j t k) (z d j t k)

theorem forced (z : Storage x) : gates x z ↔ z = constants x := by
  simp only [gates,Register.fixed_iff]
  exact ⟨fun h => funext fun d => funext fun j => funext fun t => funext fun k =>
    h d j t k,fun h => by subst z; exact fun _ _ _ _ => rfl⟩

def readPoint (z : Storage x) (t : Bool) : State x :=
  fun d j =>
    let s := fun k => Register.out (expr x d j t k) (z d j t k)
    (s .x, s .y, s .z)

theorem read_start : readPoint x (constants x) false = start x := by
  funext i j
  simp only [readPoint,constants,Register.out_values]
  rfl

theorem read_finish : readPoint x (constants x) true = finish x := by
  funext i j
  simp only [readPoint,constants,Register.out_values]
  rfl

def inside (a : State x) (d : Face x) (P : Point) :=
  ∀ c : Point, ∀ b : ℝ, (∀ j, 0 ≤ Separation.eval c b (a d j)) →
    0 ≤ Separation.eval c b P

theorem inside_iff (d : Face x) (P : Point) :
    inside x (start x) d P ↔ P ∈ polygon (Binary.data x) d := by
  rw [polygon_eq,Separation.mem_iff (Set.finite_range _)]
  simp only [inside,Set.forall_mem_range]

def unique (a : State x) (P : Point) (d : Face x) :=
  ∀ i, inside x a i P → i = d

def policy (a : State x) (r : ContactPolicy) (d e : Face x) (P Q : Point) :=
  match r with
  | .original => P = Q
  | .openFaces => unique x a P d → unique x a Q e → d = e

theorem policy_iff (r : ContactPolicy) (d e : Face x) (P Q : Point) :
    policy x (start x) r d e P Q ↔ legal (Binary.data x) r d e P Q := by
  cases r <;> simp only [policy,legal,unique,single,inside_iff]

def image (a y : State x) (d : Face x) (P X : Point) :=
  ∀ j, sqDist X (y d j) = sqDist P (a d j)

def admissible (a b y : State x) (r : ContactPolicy) :=
  (∀ d j k, sqDist (y d j) (y d k) = sqDist (a d j) (a d k)) ∧
  (∀ d e, ∀ P, inside x a d P → inside x a e P →
    ∀ Z, image x a b d P Z → image x a b e P Z →
    ∀ X Y, image x a y d P X → image x a y e P Y → X = Y) ∧
  (∀ d e, ∀ P, inside x a d P → ∀ Q, inside x a e Q →
    ∀ X, image x a y d P X → image x a y e Q X → policy x a r d e P Q)

theorem admissible_iff (r : ContactPolicy) (y : State x) :
    admissible x (start x) (finish x) y r ↔ Good x r y := by
  simp only [admissible,inside_iff,policy_iff,Good,image,Rigid,Lift]

#print axioms forced
#print axioms admissible_iff
end FiniteDrawing.Occurrence
