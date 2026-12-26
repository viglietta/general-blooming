import StripTopologyMargin
import StripSourceCrease

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set SaddleShell SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (lift)
open SaddleKin (V sub dot cross coords)
open SaddlePolygon.Boundary (turn)
open ShellScale (tiny tiny_anti tiny_pos tiny_le_one)
open ShellScale.Rational (TripleCost height_box sq_cost)

open Real

variable {ι : Type} {B : Blueprint ι} {ω τ μ η δ : ℝ}

structure Shifts (B : Blueprint ι) (ω τ : ℝ) where
  value : ∀ i, (B.panel i).Edge → ℝ
  range : ∀ i e, B.hinge i e = none → ω/2 < value i e ∧ value i e < 3*ω/2
  fresh : ∀ i e, B.hinge i e = none →
    (∀ j, ∀ h : B.edge j i, ∀ b, (B.pair j i h).far b ≠ e) → value i e = ω
  pass : ∀ i j, ∀ h : B.edge i j, ∀ b,
    value j ((B.pair i j h).far b) = ((B.pair i j h).transmit b).send
      (inset (B.joint j).start τ τ) (value i ((B.pair i j h).near b))

namespace Shifts
variable (D : Shifts B ω τ)

theorem computed (wd : width μ = ω) (dp : depth μ = τ) (i : ι) (e : (B.panel i).Edge)
    (u : B.hinge i e = none) : B.offsets.shift ⟨i,e⟩ μ = D.value i e := by
  by_cases t : ∃ j, B.inherits i e j
  · obtain ⟨j,h,b,rfl⟩ := t
    have a := computed wd dp j ((B.pair j i h).near b) (B.pFree j i h b)
    rw [D.pass,←a,←dp]
    exact B.offsets.transmitted (i:=⟨i,(B.pair j i h).far b⟩)
      (j:=⟨j,(B.pair j i h).near b⟩) (B.source_eq h b) μ
  have s : B.offsets.source ⟨i,e⟩ = none := by
    change B.source i e = none
    rw [Blueprint.source,dite_eq_right t]
  rw [B.offsets.unprescribed s,wd,D.fresh i e u (fun j h b r => t ⟨j,h,b,r⟩)]
termination_by (B.path i).length
decreasing_by rw [B.path_eq _ _ h,List.length_cons]; exact Nat.lt_succ_self _

theorem matched (wd : width μ = ω) (dp : depth μ = τ) (i : ι) (e : (B.panel i).Edge)
    (u : B.hinge i e = none) : (B.K μ i e).shift = D.value i e := by
  rw [B.eval,Blueprint.value,u]
  exact D.computed wd dp i e u

theorem inactive (i : ι) (e : (B.panel i).Edge) (j : ι) (u : B.hinge i e = some j) :
    B.offsets.source ⟨i,e⟩ = none := by
  change B.source i e = none
  apply dite_eq_right
  rintro ⟨l,h,b,rfl⟩
  rw [B.cFree] at u
  contradiction

include D

theorem bounds (wd : width μ = ω) (dp : depth μ = τ) (hp : 0 < μ) (k : B.Slot) :
    width μ/2 < B.offsets.shift k μ ∧ B.offsets.shift k μ < 3*width μ/2 := by
  obtain ⟨i,e⟩ := k
  cases u : B.hinge i e with
  | none =>
    rw [D.computed wd dp i e u,wd]
    exact D.range i e u
  | some j =>
    rw [B.offsets.unprescribed (inactive i e j u)]
    have t : 0 < width μ := pow_pos hp _
    constructor <;> linarith

theorem good (wd : width μ = ω) (dp : depth μ = τ) (s : μ ∈ Ioo (0:ℝ) (1/100))
    (mar : ∀ i, (B.panel i).polygon.Margin μ) (far : 100*μ < η)
    (turn : arctan (2*ω) ≤ δ) (bend : ∀ j, 4*ω < inset (B.joint j).start 1 1) :
    B.Good μ η δ := by
  rw [←wd] at turn
  have th (k : B.Slot) (j : ι) := SaddleMount.Strip.controls s (D.bounds wd dp s.1 k).1
    (D.bounds wd dp s.1 k).2 turn (wd.symm ▸ bend j)
  refine ⟨s,mar,far,fun k => ?_,fun k j => ?_⟩
  · obtain ⟨a,b,c,_⟩ := th k B.hub
    exact ⟨a,b,c⟩
  exact lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)) (th k j).2.2.2

#print axioms computed
#print axioms matched
#print axioms good
end Shifts

theorem small_blade {ψ : ℝ} (s : μ ∈ Ioo (0:ℝ) (1/100))
    (p : ψ ∈ Icc (4*π/9) (5*π/9)) : 4*width μ < inset ψ 1 1 := by
  have l := (inset_bounds (b:=1) zero_lt_one ⟨le_rfl,by norm_num⟩ ⟨le_rfl,by norm_num⟩ p).1
  have a : width μ ≤ μ := pow_le_of_le_one s.1.le (by linarith [s.2]) (by decide)
  linarith only [a,s.2,l]

end PairedInteger.Strip.Topology
end
