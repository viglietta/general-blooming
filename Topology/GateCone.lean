import GatePlaneCoords

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {S : Set Point} {a b c w : Point}

theorem nonnegative (cv : Convex ℝ S)
    (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hw : w ∈ S)
    (e : ProperFace S (edge a b))
    {u t : ℝ} (g : w - a = u • (b-a) + t • (c-a)) : 0 ≤ t := by
  by_contra! lt
  have d : 0 < 1-t := by linarith
  have k : 1/(1-t) ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one d).mpr (by linarith)⟩
  have m : mix3 c w (1/(1-t)) ∈ S :=
    cv hc.1 hw (sub_nonneg.mpr k.2.le) k.1.le (sub_add_cancel _ _)
  have eq : mix3 c w (1/(1-t)) = mix3 a b (u/(1-t)) := by
    rw [show w = u • (b-a) + t • (c-a) + a from (sub_eq_iff_eq_add.mp g)]
    ext <;> simp [mix3] <;> field_simp <;> ring
  have l := between ha hb ab _ (eq ▸ m)
  have mem : mix3 c w (1/(1-t)) ∈ edge a b := ⟨_,l,eq.symm⟩
  exact (extreme_edge hc (e.2.2 _ hc.1 _ hw _ k mem).1 ha.1 hb.1).elim ac.symm bc.symm

theorem local_max (hp : PlanarFace S) (cv : Convex ℝ S)
    (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : ProperFace S (edge a b)) (f : ProperFace S (edge a c))
    (z : Point) (l : dot3 z b ≤ dot3 z a) (r : dot3 z c ≤ dot3 z a)
    (hw : w ∈ S) : dot3 z w ≤ dot3 z a := by
  obtain ⟨u,t,g⟩ := coordinates hp ha hb hc ab ac bc hw
  have pt := nonnegative cv ha hb hc ab ac bc hw e g
  have pu := nonnegative cv ha hc hb ac ab bc.symm hw f (g.trans (add_comm _ _))
  have eq : dot3 z w - dot3 z a = u*(dot3 z b-dot3 z a)+t*(dot3 z c-dot3 z a) := by
    rw [show w = u • (b-a) + t • (c-a) + a from (sub_eq_iff_eq_add.mp g)]
    simp [dot3]
    ring
  exact sub_nonpos.mp (eq.trans_le (add_nonpos (mul_nonpos_of_nonneg_of_nonpos pu
    (sub_nonpos.mpr l)) (mul_nonpos_of_nonneg_of_nonpos pt (sub_nonpos.mpr r))))

theorem extremal (x y : Point) (h : dot3 x x ≤ dot3 x y) (k : dot3 y y ≤ dot3 x x) : y = x := by
  simp only [dot3] at h k
  ext <;> nlinarith [sq_nonneg (y.1-x.1),sq_nonneg (y.2.1-x.2.1),sq_nonneg (y.2.2-x.2.2)]

end SurfaceExact.Polygon
