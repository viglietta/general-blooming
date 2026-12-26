import SolverFanRigid

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open Book.Spine

variable {m : ℕ} {U : Type} [TopologicalSpace U] {P : U → Pose m}

structure Moving (P : U → Pose m) : Prop where
  apex : Continuous fun x => (P x).apex
  pivot : Continuous fun x => (P x).pivot
  sample : ∀ i, Continuous fun x => (P x).sample i

theorem normalized_cont {p : U → Point} (c : Continuous p) (h : ∀ x, 0 < Book.Spine.sq (p x)) :
    Continuous fun x => normalize (p x) :=
  ((cont_ip c c).sqrt.inv₀ (fun x => (Real.sqrt_pos.mpr (h x)).ne')).smul c

namespace Moving
variable (h : Moving P)
include h

theorem vector (i : ℕ) : Continuous fun x => (P x).vector i :=
  (h.sample _).sub h.apex

theorem e : Continuous fun x => (P x).frame.e :=
  normalized_cont ((h.sample 0).sub h.apex) (fun x => (P x).nonzero 0)

theorem n : Continuous fun x => (P x).frame.n := by
  let p := fun x => (P x).sample 0 - (P x).apex
  let w := fun x => (P x).pivot - (P x).apex
  have a : Continuous p := (h.sample 0).sub h.apex
  have b : Continuous w := h.pivot.sub h.apex
  have c : Continuous fun x => transverse (p x) (w x) :=
    ((cont_ip a b).smul a).sub ((cont_ip a a).smul b)
  exact normalized_cont c (fun x => positive_transverse ((P x).nonzero 0) (P x).genuine)

theorem b : Continuous fun x => (P x).frame.b :=
  cont_wedge h.e h.n

theorem vx (i : ℕ) : Continuous fun x => ((P x).rays.v i).x :=
  cont_ip h.e (h.vector i)

theorem vy (i : ℕ) : Continuous fun x => ((P x).rays.v i).y :=
  cont_ip h.n (h.vector i)

theorem vz (i : ℕ) : Continuous fun x => ((P x).rays.v i).z :=
  cont_ip h.b (h.vector i)

theorem invRadius (i : ℕ) : Continuous fun x => ((P x).rays.r i)⁻¹ :=
  (cont_ip (h.vector i) (h.vector i)).sqrt.inv₀ (fun x => ((P x).rays.positive i).ne')

theorem along (i : ℕ) : Continuous fun x => (P x).rays.fan.along i :=
  (h.invRadius i).mul (h.vx i)

theorem up (i : ℕ) : Continuous fun x => (P x).rays.fan.up i :=
  (h.invRadius i).mul (h.vy i)

theorem side (i : ℕ) : Continuous fun x => (P x).rays.fan.side i :=
  (h.invRadius i).mul (h.vz i)

end Moving
end TriangleTree.Blade
