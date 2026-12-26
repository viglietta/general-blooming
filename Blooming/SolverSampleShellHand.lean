import SolverSampleShellProject
import SolverSampleShellHinge
import SolverSampleZone

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet.Distributed.Twelve
open FanSample Attach FanSample.Junction
open scoped Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

namespace Mount
variable {n m i N : ℕ} {r q : ℝ} {P : V}
  {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : Space r n)
  (d : SaddleKin.Side) (h : i < n)

abbrev barAt := Junction.rail G S d h
abbrev good := Junction.valid G S d h
abbrev source := Surface (track G S d) d r i
abbrev gauge := (good G S d h).slice.chart

theorem roll (p : source G S d (i:=i) P) (q : ℝ) :
    Front.move d (barAt G S d h) q (yzOn d P) = image G S d i q P :=
  (roll_move G S d h (t:=1) (lo:=le_rfl) (hi:=by norm_num)
    (from_plane d (B:=barAt G S d h) p.on_plane) q).symm

include h in
theorem stays (p : source G S d (i:=i) P) (z : Front.depth r P = 0) :
    onEdge (track G S d) d r i P :=
  (center_or_positive G S d h p).resolve_right (by simp [level,z])

theorem base_zero (m : onEdge (track G S d) d r i P) :
    ((good G S d h).sectionFrame.basis (coords P)).1 = 0 := by
  obtain ⟨t,_,_,e⟩ := m
  rw [e]
  exact (good G S d h).zero _

theorem panel_zero (p : source G S d (i:=i) P) (z : Front.depth r P = 0) :
    ((gauge G S d h).f (yzOn d P)).1 = 0 := by
  let B := barAt G S d h
  have u := stays G S d h p z
  change ((good G S d h).sectionFrame.basis
    (coords (Front.move d B (Front.flat d B) (yzOn d P)))).1 = 0
  rw [roll G S d h p,fixed G S d u]
  exact base_zero G S d h u

theorem flat_side (p : source G S d (i:=i) P) :
    ((gauge G S d h).f (yzOn d P)).1 ≤ 0 := by
  let B := barAt G S d h
  let W := image G S d i (Front.flat d B) P
  have a := good G S d h
  have z : Front.depth r W = 0 := by
    unfold W
    rw [← roll G S d h p]
    exact a.coplanar _
  change (a.sectionFrame.basis
    (coords (Front.move d B (Front.flat d B) (yzOn d P)))).1 ≤ 0
  rw [roll G S d h p]
  rcases le_or_gt (d.X W) ((track G S d).atTime i (countAt d r W)) with e|e
  · have k := flat_clear G S d h p e
    rw [fixed G S d k]
    exact (base_zero G S d h k).le
  rw [countAt,baseline r] at e
  rw [a.across W z]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr e.le))

#print axioms panel_zero
#print axioms flat_side
end Mount
end TriangleTree.Book.Jacket.Grid
