import SolverFanIntrinsic
import SolverWingCarry
import ShellCreaseBasis

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point Placement sqDist)
open Crossing
variable {m : ℕ} (E : Placement)

def source (x : Point) := (E.onto x).choose

theorem source_spec (x : Point) : E.f (source E x) = x := (E.onto x).choose_spec

theorem source_cancel (x : Point) : source E (E.f x) = x :=
  E.injective (source_spec E _)

theorem source_distance (x y : Point) :
    sqDist (source E x) (source E y) = sqDist x y := by
  rw [← E.rigid,source_spec,source_spec]

def unplace (f : Face) : Face :=
  ⟨source E f.apex,source E f.lo,source E f.hi⟩

theorem unplace_size (f : Face) :
    Book.Spine.size (unplace E f) = Book.Spine.size f := by
  rw [Book.Spine.metric,Book.Spine.metric]
  simp only [unplace,source_distance]

def Chain.back (C : Chain m) : Chain m where
  face i := unplace E (C.face i)
  fixed i := congrArg (source E) (C.fixed i)
  joined i := congrArg (source E) (C.joined i)
  proper i := by rw [unplace_size]; exact C.proper i

theorem Chain.forward (C : Chain m) (i : Fin (m+1)) :
    transport E ((C.back E).face i) = C.face i := by
  simp only [transport,back,unplace,source_spec]

variable {C D : Chain m}

theorem Chain.back_isometric (C : Chain m) : Isometric (C.back E).pose C.pose :=
  (C.back E).isometric C (fun i => source_distance E (C.face i).hi (C.face i).apex)
    (fun i => source_distance E (C.face i).hi (C.face i).lo)
    (source_distance E (C.face 0).lo (C.face 0).apex)

theorem Isometric.link {P Q R : Pose m} (g : Isometric P Q) (h : Isometric Q R) :
    Isometric P R :=
  ⟨⟨fun i => (g.radius i).trans (h.radius i),
    fun i => (g.adjacent i).trans (h.adjacent i)⟩,
    g.hinge.trans h.hinge, g.corner.trans h.corner⟩

theorem Chain.back_cost (C : Chain m) (T δ : ℝ) :
    (C.back E).pose.cost T δ = C.pose.cost T δ :=
  (C.back_isometric E).cost_eq
    (source_distance E (C.pose.sample 0) (C.pose.sample (Fin.last m)))
    (source_distance E C.pose.pivot (C.pose.sample (Fin.last m))) T δ

end TriangleTree.Blade
