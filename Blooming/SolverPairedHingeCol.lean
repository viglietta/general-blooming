import SolverPairedHingeBase

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
open SaddleKin Matched
open DividerSpine (Sheet before)
open Scheme.Joints (parentEdge childEdge)
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

theorem mountR (k : Col I) (h : Z.link (.inl (Z.D.mount (.inr k))) (.inr (.inr k)))
    (i : (Z.baseSheet S (Z.D.mount (.inr k))).outline.Vertex)
    (e : i.val = Z.colPoint S k (-(1/2)))
    (d : ((Z.baseSheet S (Z.D.mount (.inr k))).outline.next i).val =
      Z.colPoint S k (1/2)) :
    parentEdge Z S h = (Z.baseSheet S (Z.D.mount (.inr k))).number i := by
  refine parent Z S h (k:=(Z.baseSheet S (Z.D.mount (.inr k))).number i) ?_
  have w := bar_read (Z.baseSheet S (Z.D.mount (.inr k))) i
  rw [e,d,Z.base_map,Z.base_map] at w
  exact w.trans (rev _ _)

theorem leafR (k : Col I) (h : Z.link (.inl (Z.D.mount (.inr k))) (.inr (.inr k))) :
    childEdge Z S h = (Z.sheet S (Front.finish Z S) (.inr (.inr k))).number
      (((Z.board S).bladeR k).edge) := by
  refine child Z S h (k:=(Z.sheet S (Front.finish Z S) (.inr (.inr k))).number
      (((Z.board S).bladeR k).edge)) ?_
  let T := (Z.board S).rightStrip k
  let A := Z.sheet S (Front.finish Z S) (.inr (.inr k))
  let E := (Z.board S).bladeR k
  let u : A.outline.Vertex := E.edge
  have w : A.original.foot (A.number u) =
      bar (A.world (T.joint (1/2))) (A.world (T.joint (-(1/2)))) := by
    have e : u.val = T.joint (1/2) := E.left
    have f : (A.outline.next u).val = T.joint (-(1/2)) := E.right
    rw [bar_read, e, f]
  have p (a : ℝ) : A.world (T.joint a) = coords (S.leftChain.onto r (Z.colPoint S k a)) :=
    (Z.world_eq S (Front.finish Z S) _ _).trans (congrArg coords (Z.col_lift S k _ a))
  rw [p,p] at w
  exact w

#print axioms mountR
#print axioms leafR
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
