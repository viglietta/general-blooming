import DividerSpineBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
open SaddleKin Matched
open DividerSpine (Sheet before)
open Scheme.Joints (parentEdge childEdge)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

theorem bar_read (A : Sheet) (i : A.outline.Vertex) :
    A.original.foot (A.number i) = bar (A.world i.val) (A.world (A.outline.next i).val) :=
  Set.ext (A.foot i)

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

theorem parent {i j : Tile I} (h : Z.link i j)
    {k : (Z.planar S i).Edge} (a : (Z.planar S i).foot k = Z.weld S j) :
    parentEdge Z S h = k :=
  foot_inj (Z.planar S i) ((Z.matched S (Front.finish Z S) h).1.choose_spec.trans a.symm)

theorem child {i j : Tile I} (h : Z.link i j)
    {k : (Z.planar S j).Edge} (a : (Z.planar S j).foot k = Z.weld S j) :
    childEdge Z S h = k :=
  foot_inj (Z.planar S j) ((Z.matched S (Front.finish Z S) h).2.choose_spec.trans a.symm)

end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
