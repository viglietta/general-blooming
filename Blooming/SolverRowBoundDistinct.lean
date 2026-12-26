import SolverPairedDecoder

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace RowBound

variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I) (d : B.X.layout.Face)

theorem count :
    (B.corners d).card = (vertices (B.X.polygon d)).ncard := by
  have h : Function.Injective (fun p => (p,B.X.net d p)) := fun _ _ e => (Prod.mk.inj e).1
  rw [Model.corners,Finset.card_image_of_injective _ h]
  exact (Set.ncard_eq_toFinset_card _ (B.geometry.faces d).2.2.2.1).symm

private theorem separated {P Q : Point} (h : sqDist P Q = 0) : P = Q := by
  rw [sqDist,add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h.1.1))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h.1.2)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h.2)))

variable {B d} {p q : Point × Point} (a : p ∈ B.corners d) (b : q ∈ B.corners d)
include a b

theorem first_unique (e : p.1 = q.1) : p = q := by
  apply Prod.ext e
  rw [(B.pair.mp a).2,(B.pair.mp b).2,e]

theorem second_unique (e : p.2 = q.2) : p = q := by
  apply first_unique a b
  apply separated
  rw [← B.X.net_rigid (B.corner_point a) (B.corner_point b),
    ← (B.pair.mp a).2,← (B.pair.mp b).2,e]
  simp [sqDist]

#print axioms count
#print axioms second_unique
end RowBound
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
