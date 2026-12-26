import SolverSpineMoving

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point sqDist)

theorem square (p q : Point) : sq (p-q) = sqDist p q := by
  simp [sq,ip,sqDist]
  ring

theorem polar (f : Face) :
    ip (edge f) (radial f) =
      (sqDist f.lo f.hi + sqDist f.apex f.hi - sqDist f.lo f.apex)/2 := by
  simp [ip,edge,radial,sqDist]
  ring

theorem metric (f : Face) :
    size f = sqDist f.lo f.hi * sqDist f.apex f.hi -
      ((sqDist f.lo f.hi + sqDist f.apex f.hi - sqDist f.lo f.apex)/2)^2 := by
  rw [size,lagrange,polar,edge,radial,square,square]

variable {U : Type} [TopologicalSpace U] {f : U → Face}

theorem Moving.rigid (g : Face) (a : 0 < size g)
    (l : Continuous fun x => (f x).lo) (h : Continuous fun x => (f x).hi)
    (p : Continuous fun x => (f x).apex)
    (e : ∀ x, sqDist (f x).lo (f x).hi = sqDist g.lo g.hi)
    (r : ∀ x, sqDist (f x).apex (f x).hi = sqDist g.apex g.hi)
    (s : ∀ x, sqDist (f x).lo (f x).apex = sqDist g.lo g.apex) :
    Moving f := by
  refine ⟨l,h,p,fun x => ?_⟩
  rw [metric,e,r,s,← metric]
  exact a

end TriangleTree.Book.Spine
