import DividerPlain
import DividerDetailed
import DividerSpineInvariantModel
import DividerPhaseCornerOpen

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

open Real
namespace Scheme
variable {r D : ℝ} {Z : Scheme I} {S : Scale I r D}

theorem Launch.any (L : Z.Launch S) (h : L.σ ≤ π/3) (hs : Hinge.small r L.σ)
    (hD : RoomFor I D) (A : Z.Joints S) (initial : A.At 0 L.σ (Front.dial r (home I)))
    {μ η δ : ℝ} (k : A.build.Good μ η δ) (limit : 100*μ < L.η)
    (a : A.build.Landing η) (rule : Drawing.Rule) :
    (A.routing.shell k a).data.Blooms rule ↔ I.canReverse := by
  obtain ⟨T⟩ := L.track
  have e : A.SameStart T.A := fun i =>
    ((A.get i).zero.symm.trans (initial i)).trans (T.start i).symm
  have g : T.A.build.Good μ L.η δ := e.good ⟨k.small,k.margin,limit,k.free,k.thin⟩
  have eq := e.snapshot k g a T.landing (A.dock_unique a)
  rw [DividerTree.Slabs.Actual.blooms_iff_snapshot _ _ eq]
  let B : Model I := ⟨Z,r,D,hD,S,L.σ,hs,T.A,T.initial,μ,L.η,δ,g,T.start_safe h,
    T.finish_safe h,T.landing⟩
  exact B.iff (fun yes => T.bloom g yes) rule

theorem stable (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ b : ℝ, 0 < b ∧ ∀ σ, 0 < σ → σ ≤ ε →
    (∀ τ : ℝ, 0 < τ → ∃ B : Model I, B.Z = Z ∧ B.r = r ∧ B.σ = σ ∧
      0 < B.μ ∧ B.μ < τ ∧ 100*B.μ < b ∧ B.Shape ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse) ∧
    ∀ A : Z.Joints S, A.At 0 σ (Front.dial r (home I)) →
    ∀ μ η δ : ℝ, ∀ k : A.build.Good μ η δ, 100*μ < b →
    ∀ a : A.build.Landing η, ∀ rule,
      (A.routing.shell k a).data.Blooms rule ↔ I.canReverse := by
  obtain ⟨ε,p,b,q,H⟩ := Z.uniform S
  refine ⟨ε,p,b,q,fun σ s t => ?_⟩
  obtain ⟨hs,h,L,rfl,rfl⟩ := H σ s t
  constructor
  · intro τ ht
    obtain ⟨μ,hμ,lo,g⟩ := L.thin zero_lt_one ht
    let B := L.plain_model h hs hD g
    refine ⟨B,rfl,rfl,rfl,hμ,lo,g.far,B.shape,fun rule => ?_⟩
    exact (B.canonical_iff rule).symm.trans (L.any h hs hD L.plain L.initial_at g g.far L.fixedEnd rule)
  · exact fun A i _ _ _ k f a => L.any h hs hD A i k f a

#print axioms stable
end Scheme
end FreeNet.Distributed.Twelve
