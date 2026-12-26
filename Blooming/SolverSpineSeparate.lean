import SolverSpineRotation

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

theorem side_weight (e r l : Point) (a b : ℝ) :
    side e r (a • l + b • e) = a * side e r l := by
  simpa only [zero_smul,one_smul,zero_add,one_mul,add_comm (b • e)] using
    (side_axis e r l 0 b 1 a)

theorem turn_weight (e r l : Point) (a b : ℝ) :
    turn e r (a • l + b • e) = a * turn e r l := by
  simpa only [zero_smul,one_smul,zero_add,one_mul,add_comm (b • e)] using
    (turn_axis e r l 0 b 1 a)

theorem turn_self (e r : Point) : turn e r r = 0 := by
  unfold turn ip wedge
  ring

variable {ι : Type} {P : ι → Face} {i j : ι}

theorem Hinge.compare (h : Hinge P i j) {x y : Weights}
    (eq : (P i).atPoint x = (P j).atPoint y) :
    x.a * size (P i) = y.a * aligned (P i) (P j) ∧
    y.a * opening (P i) (P j) = 0 := by
  have g : x.a • radial (P i) + x.b • edge (P i) =
      y.a • radial (P j) + y.b • edge (P i) := by
    rw [← bary,← h.edge_eq,← bary,h.hi]
    exact congrArg (fun p => p - (P i).hi) eq
  have c := congrArg (side (edge (P i)) (radial (P i))) g
  have d := congrArg (turn (edge (P i)) (radial (P i))) g
  rw [side_weight,side_weight] at c
  rw [turn_weight,turn_weight,turn_self,mul_zero] at d
  exact ⟨c,d.symm⟩

theorem Hinge.off_axis (h : Hinge P i j) (a : 0 < size (P i)) {x y : Weights}
    (px : 0 < x.a) (py : 0 < y.a)
    (eq : (P i).atPoint x = (P j).atPoint y) :
    0 < aligned (P i) (P j) ∧ opening (P i) (P j) = 0 := by
  obtain ⟨c,d⟩ := h.compare eq
  have g : 0 < y.a * aligned (P i) (P j) := by rw [← c]; exact mul_pos px a
  exact ⟨pos_of_mul_pos_right g py.le, (mul_eq_zero.mp d).resolve_left py.ne'⟩

theorem Hinge.flip (h : Hinge P i j) : Hinge P j i :=
  ⟨h.distinct.symm,h.lo.symm,h.hi.symm⟩

theorem Hinge.only_axis (h : Hinge P i j) (a : 0 < size (P i)) (b : 0 < size (P j))
    (sep : sine (P i) (P j) ≠ 0 ∨ cosine (P i) (P j) ≤ 0)
    {x y : Weights} (px : 0 ≤ x.a) (py : 0 ≤ y.a)
    (eq : (P i).atPoint x = (P j).atPoint y) : x.a = 0 ∧ y.a = 0 := by
  have z : x.a = 0 := by
    by_contra nx
    have py' : 0 < y.a := by
      apply lt_of_le_of_ne py
      intro ey
      have g := (h.compare eq).1
      rw [← ey,zero_mul] at g
      exact (mul_pos (lt_of_le_of_ne px (Ne.symm nx)) a).ne' g
    obtain ⟨c,d⟩ := h.off_axis a (lt_of_le_of_ne px (Ne.symm nx)) py' eq
    exact sep.elim (fun e => e ((sine_zero a b).mpr d))
      (fun e => (not_lt.mpr e) ((cosine_pos a b).mpr c))
  have g := (h.flip.compare eq.symm).1
  rw [z,zero_mul] at g
  exact ⟨z,(mul_eq_zero.mp g).resolve_right b.ne'⟩

end TriangleTree.Book.Spine
