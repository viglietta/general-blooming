import SolverSmallArcEvent
import SolverSmallArcCompact
import SolverSmallFamily

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Set Filter Topology

def farApart (s t : Stroke J) (r : ℝ) :=
  ∀ p ∈ swept s, ∀ q ∈ swept t, r ≤ dist p q

def joined (s t : Stroke J) (k : Inputs J) : ℝ :=
  if k.1 then t.encode k.2 else s.encode k.2

theorem joined_iff (s t : Stroke J) (r : ℝ) :
    localTest (insertScale (joined s t) r) ↔ collide s t r := Iff.rfl

variable [Fintype J]

theorem sep_compact {M : Type} [MetricSpace M] {A B : Set M} (k : IsCompact A) (l : IsCompact B)
    (a : Disjoint A B) (x : M) (i : x ∈ A) (y : M) (j : y ∈ B) :
    ∃ d > 0, ∀ u ∈ A, ∀ v ∈ B, d ≤ dist u v := by
  let f := fun z : M × M => dist z.1 z.2
  have c : Continuous f := continuous_fst.dist continuous_snd
  obtain ⟨⟨u,v⟩,⟨m,n⟩,w⟩ := (k.prod l).exists_isMinOn ⟨(x,y),i,j⟩ c.continuousOn
  exact ⟨dist u v,dist_pos.mpr (fun eq => Set.disjoint_left.mp a m (eq.symm ▸ n)),
    fun z p t q => w (show (z,t) ∈ A ×ˢ B from ⟨p,q⟩)⟩

theorem quantitative {s t : Stroke J} {r : ℝ}
    (k : IsCompact (domain s.interval)) (l : IsCompact (domain t.interval))
    (a : Disjoint (swept s) (swept t))
    (p : (∀ᶠ u in 𝓝[>] (0:ℝ), localTest (insertScale (joined s t) u)) ↔
      localTest (insertScale (joined s t) r)) :
    farApart s t r := by
  have v : (∀ᶠ u in 𝓝[>] (0:ℝ), collide s t u) ↔ collide s t r := p
  intro x i y j
  have g := sep_compact (compact_sweep k) (compact_sweep l) a x i y j
  by_contra! b
  obtain ⟨d,m,n⟩ := g
  have e : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 d := Ioo_mem_nhdsGT m
  have w := v.mpr ((collide_iff s t r).mpr ⟨x,i,y,j,b⟩)
  obtain ⟨u,h,o⟩ := (w.and e).exists
  obtain ⟨X,j₁,Y,j₂,H⟩ := (collide_iff s t u).mp h
  exact (n X j₁ Y j₂).not_gt (H.trans o.2)

#print axioms quantitative

end SweepTest
end TriangleTree.SmallTest
