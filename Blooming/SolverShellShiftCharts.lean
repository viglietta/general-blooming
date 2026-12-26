import SolverShellShiftRotation
import SolverShellShiftEquations

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open Rational SaddleKin Front
open SaddleShell (Point)
open SaddlePolygon.Ortho (mix)
open Set
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {m : ℕ} {A : DividerSpine.Sheet} {x : SaddlePolygon.Point}
    {r q : ℝ} {d : Side} {R : Rail r} {w : Window}

def Vertices (m : ℕ) (A : DividerSpine.Sheet) : Prop :=
  ∀ i : A.outline.Vertex, TripleCost m (A.world i.val)

theorem sheet_patch (v : Vertices m A) (hx : x ∈ A.region) :
    ∃ (X : Input → Point) (u t : ℝ), u ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧
      VecCost 4 (3*m+4) X ∧
      (∀ z, material z = 0 → X z ∈ A.world '' A.region) ∧
      (∀ q p b l h, X (sample u t q p b l h) = A.world x) := by
  obtain ⟨i,j,k,u,hu,t,ht,e⟩ := fan A.outline hx
  refine ⟨patch (A.world i.val) (A.world j.val) (A.world k.val),u,t,hu,ht,
    patch_cost (v i) (v j) (v k),?_,?_⟩
  · intro z hz
    obtain ⟨a,b⟩ := material_valid hz
    exact ⟨_,in_fan A.outline i j k a b,world_fan _ _ _ _ _ _⟩
  intro q p b l h
  have a := sample_material hu ht q p b l h
  rw [patch,a.2.1,a.2.2,← world_fan,e]

theorem still (v : Vertices m A) (hx : x ∈ A.region) :
    Chart (60*m+80) (A.world '' A.region) (A.world x) := by
  obtain ⟨X,u,t,hu,ht,p,f,e⟩ := sheet_patch v hx
  refine ⟨X,material,p.mono (by decide) (by omega),material_cost.mono (by decide) (by omega),
    material_nn,f,sample u t 0 0 0 0 0,?_,(sample_material hu ht 0 0 0 0 0).1,e _ _ _ _ _⟩
  exact sample_small hu ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def sweep (d : Side) (R : Rail r) (w : Window) (A : DividerSpine.Sheet) : Set Point :=
  {P | ∃ q, Window.Admits d R q w ∧ ∃ x ∈ A.region,
    coords (rotate d R q (point (A.world x))) = P}

theorem coeff_small (H : Sound d R) (q : ℝ) : |B (axis d R) q| ≤ 16 := by
  have n : 0 ≤ B (axis d R) q := div_nonneg (by positivity) (chart_pos _ _).le
  have a := (abs_le.mp (motion_bounds H.norm.1 q).2).1
  unfold C at a
  rw [abs_of_nonneg n]
  linarith only [a,mul_le_mul_of_nonneg_right H.norm.1 n]

theorem sample_rotation (H : Sound d R) (h : Window.Admits d R q w) {u t : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ p b l y, (∀ i, |sample u t q p b l y i| ≤ 16) ∧
      residual r (sq (axis d R)) (rate d R) w (sample u t q p b l y) = 0 ∧
      p = U (axis d R) q ∧ b = B (axis d R) q := by
  let a := sq (axis d R)
  let c := rate d R
  let p := U (axis d R) q
  let b := B (axis d R) q
  let l := q-Window.low r w
  let y := Window.high r a c q p b w
  let z := sample u t q p b l y
  refine ⟨p,b,l,y,?_,?_,rfl,rfl⟩
  · have f := Window.bound H h
    have k := (Bridge.scale H.toSmall).tiny
    have e : l ≤ 16 := by
      unfold l
      linarith only [Window.lo H w,k,neg_le_abs (Window.low r w),(abs_le.mp f).2]
    exact sample_small hu ht (f.trans (by norm_num))
      ((motion_bounds H.norm.1 q).1.trans (by norm_num)) (coeff_small H q) e
      (Window.high_bound H w f)
  have f : spin a z = 0 := by
    change U (axis d R) q * (1+sq (axis d R)*q^2)-2*q = 0
    rw [U,div_mul_cancel₀ _ (chart_pos _ _).ne',sub_self]
  have g : tiltEq a z = 0 := by
    change B (axis d R) q * (1+sq (axis d R)*q^2)-2*q^2 = 0
    rw [B,div_mul_cancel₀ _ (chart_pos _ _).ne',sub_self]
  have lo : loEq r w z = 0 := sub_eq_zero.mpr (Real.sq_sqrt (sub_nonneg.mpr h.1)).symm
  have hi : hiEq r a c w z = 0 := sub_eq_zero.mpr (Real.sq_sqrt h.2).symm
  change residual r a c w z = 0
  have o : material z = 0 := (sample_material hu ht q p b l y).1
  rw [residual,o,f,g,lo,hi]
  norm_num

theorem moving (v : Vertices m A) (hx : x ∈ A.region)
    (H : Sound d R) (p : Parameters m d R) (h : Window.Admits d R q w) :
    Chart (60*m+80) (sweep d R w A) (coords (rotate d R q (point (A.world x)))) := by
  obtain ⟨X,u,t,hu,ht,c,f,e⟩ := sheet_patch v hx
  refine ⟨orbit (axis d R) (hinge d R 0) X,residual r (sq (axis d R)) (rate d R) w,
    orbit_cost p.axis p.center c,residual_cost p w,residual_nn _ _ _ _,?_,?_⟩
  · intro z hz
    obtain ⟨a,b,k,g⟩ := residual_ok (d:=d) (R:=R) hz
    obtain ⟨y,hy,eq⟩ := f z a
    refine ⟨z 4,g,y,hy,?_⟩
    rw [orbit_exact b k,eq]
    rfl
  obtain ⟨p,b,l,y,small,eq,rfl,rfl⟩ := sample_rotation H h hu ht
  refine ⟨_,small,eq,?_⟩
  rw [orbit,e]
  rfl

#print axioms still
#print axioms moving
end FreeNet.Distributed.Twelve.ShellScale.Local
