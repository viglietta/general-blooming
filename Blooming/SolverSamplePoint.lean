import SolverBookPlanes
import SolverWingTable

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open Book.Attach (tangent)

def center (i : ℕ) : ℝ := i + (1 : ℝ)

def longitudinal (r : ℝ) (j : ℕ) (t : ℝ) := center j + r^24*t

def support (r : ℝ) (i j : ℕ) (v : ℝ) :=
  r^20*(center j^2-center i^2) + tangent r j*(v-center j)

def height (r : ℝ) (i j : ℕ) (p : Profile) (t : ℝ) :=
  support r i j (longitudinal r j t) + r^44*p.height t

def signed (r : ℝ) (i j : ℕ) (a : ℝ) (p : Profile) (t : ℝ) : V :=
  let v := longitudinal r j t
  let h := height r i j p t
  ⟨center i + alpha (tangent r i) (r^10) a*v + tangent r i*h,v,h⟩

def expose (d : Side) (z : V) : V := match d with
  | .left => z
  | .right => ⟨z.y,z.x,-z.z⟩

def point (d : Side) (r : ℝ) (i j : ℕ) (a : ℝ) (p : Profile) (t : ℝ) :=
  expose d (signed r i j a p t)

def atEnd (p : Profile) (b : Bool) := if b then p.high else p.low

variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

theorem signed_back (d : Side) (z : V) : expose d (expose d z) = z := by
  cases d
  · rfl
  · simp [expose]

theorem on_plane (d : Side) :
    d.plane (center i) (tangent r i) (r^10) a (point d r i j a p t) := by
  cases d
  · rfl
  · simp only [point,expose,Side.plane,rightPlane,signed,mul_neg,sub_neg_eq_add]

theorem along (d : Side) :
    d.Y (point d r i j a p t) = longitudinal r j t := by cases d <;> rfl

theorem excess (d : Side) :
    d.base (point d r i j a p t).z - support r i j (longitudinal r j t) =
      r^44*p.height t := by
  cases d <;> simp [Side.base,point,expose,signed,height]

theorem change_of_tangent :
    support r i j (longitudinal r j t) - support r i k (longitudinal r j t) =
      r^20 * ((center j-center k)^2 + 2*(center j-center k)*r^24*t) := by
  simp only [support,longitudinal,tangent,center]
  ring

#print axioms on_plane
#print axioms change_of_tangent

end TriangleTree.FanSample
