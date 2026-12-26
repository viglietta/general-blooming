import StripMeasuredVertices
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

namespace Measured
open Travel
variable {i : Tile J}

theorem distinct (A B C : Point) (h : 0 < area A B C) : 0 < gap B A := by
  by_contra! h1
  have h2 := le_antisymm h1 (nn _ _)
  have h3 : sqDist B A = 0 := by rw [← Travel.square,h2];norm_num
  have h4 := sq_pos_of_pos h
  rw [area_sq,h3,zero_mul,zero_sub] at h4
  exact (not_lt.mpr (neg_nonpos.mpr (sq_nonneg _))) h4

theorem long (b : ℕ) (a : Fin (sideCount J i)) :
    tiny (spanBits J b) ≤ gap (reference J i (step a)) (reference J i a) := by
  have q := (sizes J i).1
  have g : a ≠ back a := by
    intro e
    exact step_ne q a ((congrArg step e).trans (step_back _))
  have t := nominal_area J (step_ne q a).symm g (turn_ne q a).symm
  apply (tiny_anti (guardBits J b).2.1).trans
  apply ShellScale.height_square_floor _ (distinct _ _ _ ((tiny_pos _).trans_le t))
  rw [Travel.square]
  exact ShellScale.Rational.sq_cost (label_height J i _) (label_height J i _)

theorem small (l : 10*box J ≤ M) (a : Fin (sideCount J i)) :
    rad (reference J i a) ≤ M := by
  rw [reference,label_spec]
  exact fit J l _ _ _ (material _ _)

#print axioms long
end Measured
end PairedInteger.Strip.Topology
end
