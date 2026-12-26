import SolverSpineAngle

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

variable {U : Type} [TopologicalSpace U] {p q : U → Point}

theorem cont_ip (a : Continuous p) (b : Continuous q) :
    Continuous fun x => ip (p x) (q x) :=
  ((a.fst.mul b.fst).add (a.snd.fst.mul b.snd.fst)).add (a.snd.snd.mul b.snd.snd)

theorem cont_wedge (a : Continuous p) (b : Continuous q) :
    Continuous fun x => wedge (p x) (q x) := by
  unfold wedge
  fun_prop

structure Moving (f : U → Face) : Prop where
  lo : Continuous fun x => (f x).lo
  hi : Continuous fun x => (f x).hi
  apex : Continuous fun x => (f x).apex
  pos : ∀ x, 0 < size (f x)

namespace Moving
variable {f g : U → Face}

theorem axis (a : Moving f) : Continuous fun x => edge (f x) :=
  a.lo.sub a.hi

theorem offset (a : Moving f) : Continuous fun x => radial (f x) :=
  a.apex.sub a.hi

theorem normal (a : Moving f) : Continuous fun x => wedge (edge (f x)) (radial (f x)) :=
  cont_wedge a.axis a.offset

theorem denominator (a : Moving f) (b : Moving g) :
    Continuous fun x => normPair (f x) (g x) :=
  ((cont_ip a.normal a.normal).mul (cont_ip b.normal b.normal)).sqrt

theorem cos_cont (a : Moving f) (b : Moving g) :
    Continuous fun x => cosine (f x) (g x) :=
  (cont_ip a.normal (cont_wedge a.axis b.offset)).div (a.denominator b)
    (fun x => (norm_pos (a.pos x) (b.pos x)).ne')

theorem sin_cont (a : Moving f) (b : Moving g) :
    Continuous fun x => sine (f x) (g x) :=
  ((cont_ip a.normal b.offset).mul (cont_ip a.axis a.axis).sqrt).div (a.denominator b)
    (fun x => (norm_pos (a.pos x) (b.pos x)).ne')

end Moving
end TriangleTree.Book.Spine
