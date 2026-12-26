import SolverShellShiftMetric
import SolverShellShiftClear

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open SaddleKin SaddleMount.DividerPose.Stability SaddleShell
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

variable {M : ℝ} {P Q U V : SaddleShell.Point}

theorem mix_box {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s+t=1)
    (p : Within M (point P)) (q : Within M (point Q)) :
    Within M (point (mix3 P Q t)) := by
  have e {x y : ℝ} (a : |x| ≤ M) (b : |y| ≤ M) : |(1-t)*x+t*y| ≤ M := by
    rw [show 1-t = s by linarith only [st]]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    exact (add_le_add (mul_le_mul_of_nonneg_left a hs) (mul_le_mul_of_nonneg_left b ht)).trans_eq
      (by rw [← add_mul,st,one_mul])
  exact ⟨e p.1 q.1,e p.2.1 q.2.1,e p.2.2 q.2.2⟩

theorem all_box (A : DividerSpine.Sheet)
    (h : ∀ i : A.outline.Vertex, Within M (point (A.world i.val))) :
    ∀ x ∈ A.region, Within M (point (A.world x)) := by
  have c : Convex ℝ {x | Within M (point (A.world x))} := by
    intro x hx y hy s t hs ht st
    have u := mix_box (P:=A.world x) (Q:=A.world y) (M:=M) hs ht st hx hy
    rw [← A.world_mix] at u
    change Within M (point (A.world ((1-t) • x + t • y))) at u
    rw [show 1-t=s by linarith only [st]] at u
    exact u
  intro x hx
  rw [← A.outline.hull] at hx
  exact convexHull_min (fun v hv => h ⟨v,hv⟩) c hx

theorem box_pair (p : Within M (point P)) (q : Within M (point Q)) : sqDist P Q ≤ 12*M^2 := by
  have u {x y : ℝ} (a : |x| ≤ M) (b : |y| ≤ M) : |x-y| ≤ 2*M :=
    (abs_sub _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm)
  have d := cost_sq (P:=Q) (U:=P) (E:=2*M)
    ⟨u p.1 q.1,u p.2.1 q.2.1,u p.2.2 q.2.2⟩
  linarith only [d]

theorem anchored (p : Within M (point P)) (q : Within M (point Q))
    (v : Within M (point V)) (d : sqDist U V = sqDist P Q) :
    Within (5*M) (point U) := by
  have e := d.trans_le (box_pair p q)
  have m := p.pos
  have c {x y : ℝ} (h : (x-y)^2 ≤ 12*M^2) : |x-y| ≤ 4*M := by
    rw [← abs_of_nonneg (show 0 ≤ 4*M by positivity),← sq_le_sq]
    linarith only [h,sq_nonneg M]
  have a : SaddleMount.DividerPose.Stability.Near (4*M) (point U) (point V) := by
    unfold sqDist at e
    change |U.1-V.1| ≤ 4*M ∧ |U.2.1-V.2.1| ≤ 4*M ∧ |U.2.2-V.2.2| ≤ 4*M
    refine ⟨c ?_,c ?_,c ?_⟩ <;>
      linarith only [e,sq_nonneg (U.1-V.1),sq_nonneg (U.2.1-V.2.1),sq_nonneg (U.2.2-V.2.2)]
  exact (a.within v).mono (by linarith)

variable {n : ℕ} {I : SingleCut.Instance n} {D : ℝ}
    {Z : Scheme I} {S : Scale I (front (bound I)) D}

theorem support_fixed (q : Blade I → ℝ) (s : DividerTree.Support (groups I))
    (x : SaddlePolygon.Point) : Z.spatial S q (.inl s) x = Z.spatial S 0 (.inl s) x := by
  simp only [Scheme.spatial,Sum.elim_inl]

theorem moving_box (p : Fits Z S M 0) (q : Blade I → ℝ) : Fits Z S (5*M) q := by
  intro i x hx
  rcases i with s|b
  · have h := p (.inl s) x hx
    rw [support_fixed q s x]
    exact h.mono (by linarith only [h.pos])
  obtain ⟨e,he⟩ := Z.attach_match S b
  obtain ⟨f,hf⟩ := Z.leaf_match S q b
  let A := Z.base S (Z.D.mount b)
  let Y := A.corner e false
  have uy : Y ∈ A.foot e := A.corner_mem e false
  have a : Y ∈ (Z.panelAt S 0 (.inl (Z.D.mount b))).front := A.on_front e uy
  have c : Y ∈ (Z.panelAt S q (.inr b)).front := by
    apply (Z.panelAt S q (.inr b)).on_front f
    rw [hf,← he]
    exact uy
  obtain ⟨z,hz,ez⟩ := (Z.front_iff S 0 _ Y).mp a
  obtain ⟨y,hy,ey⟩ := (Z.front_iff S q _ Y).mp c
  have w := p (.inl (Z.D.mount b)) z hz
  rw [ez,← ey] at w
  exact anchored (p (.inr b) x hx) (p (.inr b) y hy) w (spatial_rigid Z S (.inr b) q 0 x y)

theorem vertices_fit
    (v : ∀ i, ∀ j : (Z.sheet S 0 i).outline.Vertex,
      Within M (point (Z.spatial S 0 i j.val))) (q : Blade I → ℝ) :
    Fits Z S (5*M) q := by
  apply moving_box _ q
  intro i x hx
  have h (j : (Z.sheet S 0 i).outline.Vertex) :
      Within M (point ((Z.sheet S 0 i).world j.val)) := by
    rw [Z.world_eq]
    exact v i j
  have e : x ∈ (Z.sheet S 0 i).region := by rw [Z.region_eq]; exact hx
  have u := all_box (Z.sheet S 0 i) h x e
  rw [Z.world_eq] at u
  exact u

#print axioms moving_box
#print axioms vertices_fit
end FreeNet.Distributed.Twelve.ShellScale
