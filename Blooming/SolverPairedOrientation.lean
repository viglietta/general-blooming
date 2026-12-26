import SolverPairedSupports
import DividerSpineOriginal

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddlePolygon SaddlePolygon.Ortho
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {C : Ω → Chart} {u v d : Ω → ℝ}

theorem pick_pos (q : Scalar s d) (nz : ∀ x, d x ≠ 0)
    (a : Scalar s u) (b : Scalar s v) :
    Scalar s (fun x => if 0 < d x then u x else v x) := by
  have h := ((Scalar.one s).add (q.div (magnitude q))).div (Scalar.numeral s 2)
  apply (b.add (h.mul (a.sub b))).change
  intro x
  rcases (nz x).lt_or_gt with g|g
  · rw [ite_eq_right g.not_gt,abs_of_neg g,div_neg_eq_neg_div,div_self (nz x)]
    ring
  · rw [ite_eq_left g,abs_of_pos g,div_self (nz x)]
    ring

structure ChartData (s : Ω → Word) (C : Ω → Chart) : Prop where
  map : ∀ p, PointData s p → PointData s (fun x => (C x).f (p x))

namespace ChartData
variable {a b : Ω → Point}

theorem det (h : ChartData s C) : Scalar s (fun x => (C x).det) := by
  have u := Scalar.one s
  have z := Scalar.zero s
  have o := h.map (fun _ => (0,0)) ⟨z,z⟩
  have p := h.map (fun _ => (1,0)) ⟨u,z⟩
  have q := h.map (fun _ => (0,1)) ⟨z,u⟩
  exact ((p.fst.sub o.fst).mul (q.snd.sub o.snd)).sub ((p.snd.sub o.snd).mul (q.fst.sub o.fst))

theorem choose (h : ChartData s C) (p : PointData s a) (q : PointData s b) :
    PointData s (fun x => if 0 < (C x).det then a x else b x) := by
  constructor
  · exact (pick_pos h.det (fun x => (C x).regular) p.fst q.fst).change
      fun x => by split <;> rfl
  · exact (pick_pos h.det (fun x => (C x).regular) p.snd q.snd).change
      fun x => by split <;> rfl

variable {K : Ω → Set Point} {P : ∀ x, Boundary.Outline (K x)}
  {i : ∀ x, (P x).Vertex}

theorem origin (h : ChartData s C)
    (p : PointData s (fun x => (i x).val))
    (q : PointData s (fun x => ((P x).next (i x)).val)) :
    PointData s (fun x => ((C x).start (P x) (i x)).val) := by
  have e : (fun x => ((C x).start (P x) (i x)).val) =
      fun x => if 0 < (C x).det then (C x).f (i x).val
      else (C x).f ((P x).next (i x)).val := by
    funext x
    rw [Chart.start]
    split <;> rfl
  rw [e]
  exact h.choose (h.map _ p) (h.map _ q)

theorem endpoint (h : ChartData s C)
    (p : PointData s (fun x => (i x).val))
    (q : PointData s (fun x => ((P x).next (i x)).val)) :
    PointData s (fun x => (((C x).convert (P x)).next ((C x).start (P x) (i x))).val) := by
  have e : (fun x => (((C x).convert (P x)).next ((C x).start (P x) (i x))).val) =
      fun x => if 0 < (C x).det then (C x).f ((P x).next (i x)).val
      else (C x).f (i x).val := by
    funext x
    rw [Chart.start]
    rcases (C x).regular.lt_or_gt with g|g
    · rw [ite_eq_right g.not_gt,ite_eq_right g.not_gt,(C x).reverse _ g]
      rfl
    · rw [ite_eq_left g,ite_eq_left g,(C x).forward _ g]
      rfl
  rw [e]
  exact h.choose (h.map _ q) (h.map _ p)

#print axioms det
#print axioms origin
#print axioms endpoint
end ChartData
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
