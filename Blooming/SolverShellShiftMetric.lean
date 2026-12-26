import SolverShellShiftModel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open BitGrid SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {b : ℕ}

theorem height_floor {x : ℝ} (h : Height b x) (p : 0 < x) : tiny b ≤ x := by
  obtain ⟨n,d,hd,_,hb,e⟩ := h.positive
  have v : 0 < (n:ℝ) := e ▸ mul_pos (by exact_mod_cast hd) p
  have nn : 0 < n := by exact_mod_cast v
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from nn)
  have z : (d:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hb
  rw [tiny,div_le_iff₀ (by positivity),mul_comm]
  exact (y.trans_eq e.symm).trans (mul_le_mul_of_nonneg_right z p.le)

theorem height_square_floor {x : ℝ} (h : Height b (x^2)) (p : 0 < x) : tiny b ≤ x := by
  rcases le_total x 1 with a|a
  · exact (height_floor h (pow_pos p 2)).trans (pow_le_of_le_one p.le a (by decide))
  exact (tiny_anti (Nat.zero_le b)).trans ((show tiny 0 ≤ 1 by norm_num [tiny]).trans a)

def separation (p q : Point) := (q.1-p.1)^2+(q.2-p.2)^2

theorem area_cost {p q u : Point} (e : Height b (separation p q))
    (f : Height b (separation p u)) (g : Height b (separation q u)) :
    Height (8*b+7) ((turn p q u)^2) := by
  have h : (turn p q u)^2 = separation p q * separation p u -
      ((separation p q + separation p u - separation q u)/2)^2 := by
    unfold turn separation
    ring
  rw [h]
  exact ((e.mul f).sub ((((e.add f).sub g).div Height.two).pow 2)).mono (by omega)

variable {K : Set Point}

theorem metric_margin (P : Outline K) (h : ∀ i j : P.Vertex, Height b (separation i.val j.val)) :
    P.Margin (tiny (10*b+7)) := by
  have side (i : P.Vertex) : Height b ((P.len i)^2) := by
    rw [Outline.len,Real.sq_sqrt (by positivity)]
    exact h i (P.next i)
  have area (i j k : P.Vertex) := area_cost (h i j) (h i k) (h j k)
  have upper := tiny_anti (show 7 ≤ 10*b+7 by omega)
  refine ⟨⟨tiny_pos _,upper.trans_lt (by norm_num [tiny])⟩,?_,?_⟩
  · intro i
    apply height_square_floor _ (P.det_pos 0 i)
    rw [P.det_formula,div_pow,mul_pow]
    exact ((area i (P.next i) (P.next (P.next i))).div ((side i).mul (side (P.next i)))).mono
      (by omega)
  · intro i k ik pk
    apply height_square_floor _ (P.away 0 i k ik pk)
    rw [P.slack_formula,div_pow]
    exact ((area k (P.next k) i).div (side k)).mono (by omega)

theorem sheet_margin (A : DividerSpine.Sheet)
    (h : ∀ i j : A.outline.Vertex, Height b (SaddleShell.sqDist (A.world i.val) (A.world j.val))) :
    A.original.polygon.Margin (tiny (10*b+7)) := by
  apply metric_margin
  intro i j
  obtain ⟨a,rfl⟩ := A.chart.onto A.outline i
  obtain ⟨c,rfl⟩ := A.chart.onto A.outline j
  have hc := h c a
  rw [DividerSpine.Sheet.world,DividerSpine.Sheet.world,A.frame.rigid] at hc
  change Height b (separation (A.chart.f a.val) (A.chart.f c.val))
  simpa only [SaddleShell.sqDist,separation,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] using hc

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}

open SaddleKin
open SaddleShell (sqDist)

theorem dial_rigid {d : Side} {R : Rail r} (H : Front.Sound d R)
    (u v : ℝ) (x y : Point) :
    sqDist (coords (Front.move d R u x)) (coords (Front.move d R u y)) =
      sqDist (coords (Front.move d R v x)) (coords (Front.move d R v y)) := by
  rw [← H.place_read,← H.place_read,← H.place_read,← H.place_read,
    (H.place u).rigid,(H.place v).rigid]

theorem spatial_rigid (Z : Scheme I) (S : Scale I r D) (i : Tile I)
    (q q' : Blade I → ℝ) (x y : Point) :
    sqDist (Z.spatial S q i x) (Z.spatial S q i y) =
      sqDist (Z.spatial S q' i x) (Z.spatial S q' i y) := by
  rcases i with p|l|k <;>
    simp only [Scheme.spatial,Front.put,Sum.elim_inl,Sum.elim_inr]
  · exact dial_rigid (Front.soundL Z S l) (q (.inl l)) (q' (.inl l)) x y
  · exact dial_rigid (Front.soundR Z S k) (q (.inr k)) (q' (.inr k)) x y

theorem reference_margin (Z : Scheme I) (S : Scale I r D) (i : Tile I)
    (q : Blade I → ℝ) (h : ∀ j k : (Z.sheet S (Front.finish Z S) i).outline.Vertex,
      Height b (SaddleShell.sqDist (Z.spatial S q i j.val) (Z.spatial S q i k.val))) :
    (Z.planar S i).polygon.Margin (tiny (10*b+7)) := by
  refine sheet_margin (Z.sheet S (Front.finish Z S) i) ?_
  intro j k
  rw [Z.world_eq,Z.world_eq,spatial_rigid Z S i _ q]
  exact h j k

#print axioms reference_margin
#print axioms metric_margin
#print axioms sheet_margin
end FreeNet.Distributed.Twelve.ShellScale
