import IntegerTrianglePassage
import IntegerTriangleMinimum
import SolverSmallWorking
import SolverSampleShellPrices
noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
open Book.Jacket.Repaired
open Blade.Joint (Corner)
open Comparisons Comparisons.Wing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 360000

theorem changed_count {k : ℕ} (J : SingleCut.Instance k) :
    Fintype.card (Changed J) = Fintype.card (A J) + Fintype.card (B J) + 3 := by
  let u : Changed J → {p // flip J p = true} := fun x => ⟨some x.1,x.2⟩
  have b : Function.Bijective u := by
    constructor
    · intro x y e
      exact Subtype.ext (Option.some.inj (congrArg Subtype.val e))
    rintro ⟨(_|x),z⟩
    · cases z
    exact ⟨⟨x,z⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective u b)).trans (exact_count J)

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
variable {M g : X → ℝ}
include h ord

theorem read_factor (a : Scalar s M) (b : Scalar s g) :
    Scalar s (fun x => rateDiv (I x) (M x) (g x)) := by
  have cuts : Count s (fun x => Fintype.card (Casing.Cut (I x))) := by
    have e (x) : Fintype.card (Skin (I x)) + 2 = Fintype.card (Casing.Cut (I x)) :=
      Growth.Rim.Fit.vertex_count (Growth.Cover.census _)
    simp_rw [← e]
    exact Count.add (skin_list h ord).card (Count.const s 2)
  have changes : Count s (fun x => Fintype.card (Changed (I x))) := by
    simp_rw [changed_count]
    exact Count.add (Count.add (Serial.board h).1.card (Serial.board h).2.1.card) (Count.const s 3)
  let two := Scalar.numeral s 2
  have p := two.mul ((Scalar.one s).add ((two.mul a).div b))
  exact (Scalar.natural cuts).mul ((Scalar.one s).add ((Scalar.natural changes).mul p))

theorem repaired_material {p : ∀ x, Casing.Site (I x) → Point} (a : OnSites s p) :
    Attach.PageData (Computes.extend s (names I))
      (fun y => triangles (I y.1) (p y.1) y.2) := by
  have k (c : Corner) :
      VectorData (Computes.extend s (names I))
        (fun y => SaddleKin.point (c.get (triangles (I y.1) (p y.1) y.2))) := by
    let j := fun y : Sigma (fun x => Skin (I x)) =>
      (⟨y.1,sewn (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Site (I x)))
    have l := Output.vector_lift a j ((Computes.outer s (names I)).pair (repaired_site h ord c))
    cases c <;> exact l
  exact ⟨k .apex,k .lo,k .hi⟩

def repaired_plan {p : ∀ x, Casing.Site (I x) → Point} (a : OnSites s p)
    (b : ∀ x, Reader.Rows (disk (I x)) (p x ∘ Casing.sew (I x)) (triangles (I x) (p x))) :
    Output.Plan s (fun x => Skin (I x)) (fun x => triangles (I x) (p x))
      (fun x => Address.terminal (b x).linkage (triangles (I x) (p x))) :=
  Address.plan (tree:=fun x => (repairedNet (I x)).toRooted)
    (L:=fun x => (b x).linkage)
    (source h ord (f:=fun x => triangles (I x) (p x)) (repaired_material h ord a))
    (paired (P:=fun x => repairedNet (I x)) (D:=fun x => disk (I x))
      (p:=fun x => p x ∘ Casing.sew (I x)) (f:=fun x => triangles (I x) (p x))
      (hinges h ord) (skin_names h ord) (repaired_cut h ord) b (repaired_material h ord a))

#print axioms read_factor
#print axioms repaired_plan
end TriangleTree.SmallTest
end
