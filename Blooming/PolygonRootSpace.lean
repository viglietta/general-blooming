import PolygonRootOutput
import RigidDisk

noncomputable section
namespace SaddlePolygon.Root
open FreeNet
variable {E V : Type} [Fintype E] [Fintype V]

def lift (E V : Type) [Fintype E] [Fintype V] (p : Point) : SaddleKin.V :=
  ⟨p.1,p.2,1/(rho E V)^3+(rho E V)^10*(p.1-p.2)⟩

theorem rooted_iff (p : SaddleKin.V) :
    rooted E V p ↔ ∃ v ∈ root E V, lift E V v = p := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨(p.x,p.y),h,?_⟩
    unfold SaddleKin.Q at e
    exact SaddleKin.V.ext rfl rfl (sub_eq_zero.mp e)
  · rintro ⟨v,h,rfl⟩
    exact ⟨h,sub_self _⟩

theorem spatial_rational (j : (poly E V).Vertex) : RatVec (lift E V j.val) := by
  obtain ⟨a,b⟩ := rational j
  have q : RatVal (rho E V) := (rational_rig (E:=E) (V:=V)).r
  simp only [lift,RatVec]
  exact ⟨a,b,by polyRat⟩

def along (i : Pin E V) (u : ℝ) := match side i with
  | .left => center i+(u-1/2)
  | .right => center i-(u-1/2)

def pin (i : Pin E V) (t : ℝ) := (side i).centerPt (sc E V) (ix i) t

theorem attachment (i : Pin E V) (u : ℝ) :
    lift E V (point (some i) u) = pin i (along i u) := by
  cases i <;> rfl

theorem along_bound (i : Pin E V) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    |along i u - center i| ≤ 1/2 := by
  cases i <;> simp only [along,side,abs_le] <;> constructor <;> linarith [h.1,h.2]

theorem in_leaf (G : Network E V) (j₀ : V) (i : Pin E V) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (along i u,(pin i (along i u)).z) ∈ onLeaf G j₀ i := by
  have h := along_bound i hu
  cases i <;> apply subset_convexHull ℝ _ <;> exact Or.inl ⟨h,rfl⟩

theorem original_pin (i : Pin E V) (t : ℝ) :
    original i t (pin i t).z = pin i t := by
  have h := ((side i).plate (sc E V) (range i).1 (range i).2).dpos.ne'
  rcases i with l|k
  · let j : Pin E V := .inl l
    have e : SaddleKin.leftPlane (ix j) (2*(rho E V)^20*ix j) ((rho E V)^10)
        ((rig E V).A l) (pin j t) :=
      ((SaddleKin.left_axis (M:=1/(rho E V)^3) h).mpr rfl).1
    exact SaddleKin.V.ext e.symm rfl rfl
  · let j : Pin E V := .inr k
    have e : SaddleKin.rightPlane (ix j) (2*(rho E V)^20*ix j) ((rho E V)^10)
        ((rig E V).B k) (pin j t) :=
      ((SaddleKin.right_axis (M:=1/(rho E V)^3) h).mpr rfl).1
    exact SaddleKin.V.ext rfl e.symm rfl

theorem joined (b : Angles E V) (i : Pin E V) (u : ℝ) :
    moved b i (along i u) (pin i (along i u)).z = lift E V (point (some i) u) := by
  rw [placed,original_pin,attachment]
  exact fixed b i (along i u)

#print axioms SaddlePolygon.Root.rooted_iff
#print axioms SaddlePolygon.Root.spatial_rational
#print axioms SaddlePolygon.Root.in_leaf
#print axioms SaddlePolygon.Root.joined

end SaddlePolygon.Root
