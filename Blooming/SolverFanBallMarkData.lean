import SolverSmallMarks
import SolverFanBallMarks
import SolverBookAddressSew

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open Deform
open SaddleShell (Point)
open SaddleKin (point)
open Serial (code)
set_option synthInstance.maxSize 512
open Bridge.Emit (ones)

theorem prepend_count {a : ∀ x, A x} {f : ∀ x, A x → ℕ}
    (b : Listed s A) (w : Computes s (fun x => code (a x)))
    (k : Count (Computes.extend s (labels A)) (fun y => f y.1 y.2)) :
    Count (Computes.extend s (labels A))
      (fun y => Marks.prepend (a y.1) (f y.1) y.2) := by
  have t := b.tag id (Computes.source s) (i:=a) w
  apply (Count.branch (Count.eq b.tags (t.weaken (labels A)))
    (Count.const _ 0) (Count.add k (Count.const _ 1))).change
  rintro ⟨x,i⟩
  change ones (if SerialTag.tag i = SerialTag.tag (a x) then 0 else f x i + 1) =
    ones (Marks.prepend (a x) (f x) i)
  simp only [SerialTag.inj.eq_iff,Marks.prepend]

theorem numbered_data (u : Listed s A) {a b c d : ∀ x, A x}
    (good : ∀ x, Four.distinct (a x,b x,c x,d x))
    (l : Computes s (fun x => code (a x))) (m : Computes s (fun x => code (b x)))
    (p : Computes s (fun x => code (c x))) (r : Computes s (fun x => code (d x))) :
    MarkData s (fun x => Marks.numbered (a x) (b x) (c x) (d x) (good x)
      SerialTag.tag SerialTag.inj) := by
  have w := prepend_count (a:=d) (f:=fun _ => SerialTag.tag) u r u.tags
  have y := prepend_count (a:=c) (f:=fun x => Marks.prepend (d x) SerialTag.tag) u p w
  have z := prepend_count (a:=b)
    (f:=fun x => Marks.prepend (c x) (Marks.prepend (d x) SerialTag.tag)) u m y
  have t := prepend_count (a:=a)
    (f:=fun x => Marks.prepend (b x) (Marks.prepend (c x) (Marks.prepend (d x) SerialTag.tag)))
    u l z
  exact ⟨l,m,p,r,Scalar.natural t⟩

open Comparisons Comparisons.Wing
open Book.Jacket.Casing Book.Development.Address
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

include h ord

theorem fixed_data :
    MarkData s (fun x => fixed (I x) SerialTag.tag SerialTag.inj) := by
  have z := Computes.const s [false]
  have l := Count.mul (Count.const s 2) (Serial.board h).2.1.card
  have u := Count.const s 0
  refine numbered_data (site_list h ord) (a:=fun x => axisHi (I x))
    (b:=fun x => axisLo (I x)) (c:=fun x => eastApex (I x)) (d:=fun x => westApex (I x))
    (fun x => four (I x)) ?_ ?_ ?_ ?_
  · exact z.pair (right_id h (j:=fun x => ⟨2*Fintype.card (B (I x)),by omega⟩) l)
  · exact z.pair (right_id h (j:=fun x => ⟨2*Fintype.card (B (I x))+1,by omega⟩)
      (Count.add l (Count.const s 1)))
  · exact z.pair (right_id h (j:=fun _ => 0) u)
  exact z.pair (left_id (I:=I) (j:=fun _ => 0) u)

#print axioms numbered_data
#print axioms fixed_data
end TriangleTree.SmallTest
