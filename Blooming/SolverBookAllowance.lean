import SolverBookCompact
import SolverBookScreen
import SolverBookBinding

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Filter Set Topology
open SaddleShell (Point)
open SaddleKin (point)
open Attach

variable {δ : ℝ} (w : |δ| ≤ 3) (lo : r^2 ≤ δ)
    (R : Route S T)

def Separate (θ : ℝ) (v : Blade I → ℝ) (i : A I) (j : B I) :=
  ∀ P Q : V, (rowChart S T w i).contains P → (colChart S T w j).contains Q →
  (swing (footL I S) (footR I T) θ).move (leftAt S i (v (.inl i)) P) ≠
    rightAt T j (v (.inr j)) Q

include lo in
theorem blades_near (i : A I) (j : B I) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ v ∈ R.K, Separate S T w θ v i j := by
  let X := (Blade I → ℝ) × Point × Point
  let f : X × ℝ → Point := fun x =>
    coords ((swing (footL I S) (footR I T) x.2).move
      (leftAt S i (x.1.1 (.inl i)) (point x.1.2.1)))
  let g : X × ℝ → Point := fun x =>
    coords (rightAt T j (x.1.1 (.inr j)) (point x.1.2.2))
  have k := R.compact.prod ((closed_material (rowChart S T w i)).prod
    (closed_material (colChart S T w j)))
  have a : Continuous f := by
    have u : Continuous (fun x : X × ℝ => x.1.1 (.inl i)) :=
      (continuous_apply (.inl i : Blade I)).comp continuous_fst.fst
    have q := roll_cont (P:=fun x : X × ℝ => x.1.2.1)
      .left r (orderL I i).val (rowRate S i) u continuous_fst.snd.fst
    have z := swing_cont (t:=fun x : X × ℝ => x.2) (footL I S) (footR I T) continuous_snd q
    exact z
  have b : Continuous g := by
    have u : Continuous (fun x : X × ℝ => x.1.1 (.inr j)) :=
      (continuous_apply (.inr j : Blade I)).comp continuous_fst.fst
    have z := roll_cont (P:=fun x : X × ℝ => x.1.2.2) .right r (orderR I j).val (colRate T j) u continuous_fst.snd.snd
    exact z
  have e : ∀ x ∈ R.K ×ˢ material (rowChart S T w i) ×ˢ material (colChart S T w j),
      f (x,0) ≠ g (x,0) := by
    rintro ⟨v,P,Q⟩ ⟨h,p,q⟩ eq
    simp only [f,g,still] at eq
    exact apart S T w lo i j (P:=point P) (Q:=point Q) p q (R.stage v h) (congrArg SaddleKin.point eq)
  refine (tube k a b e).mono ?_
  intro θ h v hv P Q p q eq
  exact h (v,coords P,coords Q) ⟨hv,p,q⟩ (congrArg coords eq)

theorem narrow_near : ∀ᶠ θ in 𝓝 0, Narrow θ := by
  have a : Continuous (fun θ : ℝ => |Real.sin θ|) := by fun_prop
  have b : Continuous (fun θ : ℝ => |1-Real.cos θ|) := by fun_prop
  have k := (a.continuousAt (x:=0)).eventually (gt_mem_nhds
    (show |Real.sin 0| < 1/1000 by norm_num))
  have m := (b.continuousAt (x:=0)).eventually (gt_mem_nhds
    (show |1 - Real.cos 0| < 1/1000 by norm_num))
  exact (k.and m).mono fun _ h => ⟨le_of_lt h.1,le_of_lt h.2⟩

structure Clearance (θ : ℝ) : Prop where
  narrow : Narrow θ
  apart : ∀ i j, ∀ v ∈ R.K, Separate S T w θ v i j

include lo in
theorem allowance :
    ∃ η : ℝ, 0 < η ∧ ∀ θ, |θ| ≤ η → Clearance S T w R θ := by
  have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    blades_near S T w lo R i j
  obtain ⟨u,h,a⟩ := Metric.mem_nhds_iff.mp (narrow_near.and e)
  refine ⟨u/2,half_pos h,?_⟩
  intro θ q
  have g : θ ∈ Metric.ball (0:ℝ) u := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact q.trans_lt (half_lt_self h)
  exact ⟨(a g).1,(a g).2⟩

#print axioms allowance
end TriangleTree.Book.Clear
