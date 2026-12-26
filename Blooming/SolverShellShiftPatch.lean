import SolverShellShiftLocal
import SolverShellShiftFan
import SolverShellShiftLift

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open FiniteDrawing.FiniteZero.Minimum
open BitGrid Rational
open SaddleShell (Point mix3)
open Set
set_option maxHeartbeats 500000

variable {m n d : ℕ}

def patch (A B C : Point) (z : Input) := mix3 A (mix3 B C ((z 2)^2)) ((z 0)^2)

def disk (i j : Fin 9) (z : Input) := ((z i)^2+(z j)^2-1)^2
def material (z : Input) := disk 0 1 z + disk 2 3 z

theorem disk_cost (i j : Fin 9) : RationalCost 4 4 (disk i j) := by
  have a := ((RationalCost.coord i).pow 2).add ((RationalCost.coord j).pow 2)
  have c : RationalCost (ι:=Fin 9) 2 0 (fun _ => 1) :=
    (RationalCost.const Height.one).mono (by decide) le_rfl
  exact (a.sub c).pow 2

theorem material_cost : RationalCost 4 9 material :=
  (disk_cost 0 1).add (disk_cost 2 3)

theorem material_nn (z : Input) : 0 ≤ material z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem material_valid {z : Input} (e : material z = 0) :
    (z 0)^2 ∈ Icc (0:ℝ) 1 ∧ (z 2)^2 ∈ Icc (0:ℝ) 1 := by
  have f (i j : Fin 9) (a : disk i j z = 0) : (z i)^2 ∈ Icc (0:ℝ) 1 := by
    have h : (z i)^2+(z j)^2-1 = 0 := sq_eq_zero_iff.mp a
    exact ⟨sq_nonneg _,by linarith only [h,sq_nonneg (z j)]⟩
  have h : disk 0 1 z = 0 ∧ disk 2 3 z = 0 :=
    (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e
  exact ⟨f _ _ h.1,f _ _ h.2⟩

theorem interpolate_cost {F G : Input → ℝ} (a : RationalCost d m F)
    (b : RationalCost d n G) (i : Fin 9) :
    RationalCost (2+d) (m+n+2) (fun z => (1-(z i)^2)*F z+(z i)^2*G z) := by
  have v := (RationalCost.coord i).pow 2
  have c : RationalCost (ι:=Fin 9) 2 0 (fun _ => 1) :=
    (RationalCost.const Height.one).mono (by decide) le_rfl
  exact (((c.sub v).mul a).add (v.mul b)).mono le_rfl (by omega)

theorem mix_cost {X Y : Input → Point} (a : VecCost d m X) (b : VecCost d n Y) (i : Fin 9) :
    VecCost (2+d) (m+n+2) (fun z => mix3 (X z) (Y z) ((z i)^2)) :=
  ⟨interpolate_cost a.1 b.1 i,interpolate_cost a.2.1 b.2.1 i,interpolate_cost a.2.2 b.2.2 i⟩

theorem vec_const {A : Point} (a : TripleCost m A) : VecCost (ι:=Fin 9) 0 m (fun _ => A) :=
  ⟨RationalCost.const a.1,RationalCost.const a.2.1,RationalCost.const a.2.2⟩

theorem patch_cost {A B C : Point} (a : TripleCost m A) (b : TripleCost m B) (c : TripleCost m C) :
    VecCost 4 (3*m+4) (patch A B C) := by
  have p := mix_cost (vec_const b) (vec_const c) 2
  exact (mix_cost ((vec_const a).mono (by decide : 0 ≤ 2) le_rfl) p 0).mono le_rfl (by omega)

def sample (u v q x y l h : ℝ) : Input :=
  ![Real.sqrt u,Real.sqrt (1-u),Real.sqrt v,Real.sqrt (1-v),q,x,y,Real.sqrt l,Real.sqrt h]

theorem sample_material {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (q x y l h : ℝ) :
    let z := sample u v q x y l h
    material z = 0 ∧ z 0 ^ 2 = u ∧ z 2 ^ 2 = v := by
  intro z
  have a : (z 0)^2 = u := Real.sq_sqrt hu.1
  have b : (z 1)^2 = 1-u := Real.sq_sqrt (sub_nonneg.mpr hu.2)
  have c : (z 2)^2 = v := Real.sq_sqrt hv.1
  have d : (z 3)^2 = 1-v := Real.sq_sqrt (sub_nonneg.mpr hv.2)
  exact ⟨by unfold material disk; rw [a,b,c,d]; ring,a,c⟩

theorem sample_small {u v q x y l h : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hq : |q| ≤ 16) (hx : |x| ≤ 16) (hy : |y| ≤ 16) (hl : l ≤ 16) (hh : h ≤ 16) :
    ∀ i, |sample u v q x y l h i| ≤ 16 := by
  have a {z : ℝ} (p : z ≤ 16) : |Real.sqrt z| ≤ 16 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [p]⟩
  intro i
  fin_cases i
  · exact a (by linarith only [hu.2] : u ≤ 16)
  · exact a (by linarith only [hu.1] : 1-u ≤ 16)
  · exact a (by linarith only [hv.2] : v ≤ 16)
  · exact a (by linarith only [hv.1] : 1-v ≤ 16)
  · exact hq
  · exact hx
  · exact hy
  · exact a hl
  exact a hh

#print axioms patch_cost
#print axioms sample_small
end FreeNet.Distributed.Twelve.ShellScale.Local
