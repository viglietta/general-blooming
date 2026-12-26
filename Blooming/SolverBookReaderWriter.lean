import SolverBookReaderLookup
import SolverBookReaderLink
import SolverBookAddressSew

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Reader Growth
open Blade.Joint (Corner)
open Attach (PageData)
variable {F A : X → Type} [∀ x, Layout (F x)] [∀ x, Layout (A x)]
    [∀ x, FreeNet.SerialTag (A x)] {P : ∀ x, Patch (F x) (A x)}
    {D : ∀ x, Diagram (P x)}

theorem paired {p : ∀ x, A x → SaddleShell.Point} {f : ∀ x, F x → Face}
    (u : Parents s (labels F) (fun x => (P x).toRooted)) (w : Listed s A)
    (r : ∀ c : Corner, Read (A:=F) s (fun x i => code ((D x).id i c)))
    (b : ∀ x, Rows (D x) (p x) (f x))
    (a : PageData (family s F) (fun y => f y.1 y.2)) :
    Tables s (labels F) (tree:=fun x => (P x).toRooted) (fun x => (b x).linkage) := by
  refine ⟨u,?_,?_⟩
  · refine Reorder.page ?_ (page_lift a (towards P) (towards_cost u))
    constructor
    intro c
    exact ⟨fun y => (D y.1).upper y.2 c,
      select_cost u w r (fun m => ones (Output.index ((Reader.order m).2 c))),
      fun _ => get_sort _ _ _⟩
  refine Reorder.page ?_ a
  constructor
  intro c
  exact ⟨fun y => (D y.1).lower y.2 c,
    select_cost u w r (fun m => ones (Output.index ((Reader.order m).1 c))),
    fun _ => get_sort _ _ _⟩

open SaddleShell (Point)
open SaddleKin (point)
open Jacket
open Cover (Skin)
open Comparisons Bridge

def chart {l : ℕ} (J : SingleCut.Instance l) : Diagram (Cover.net J) :=
  Diagram.ofFrame (Cover.fit J).frame (Rim.Fit.vertex_count (Cover.census J)).le
    (Casing.cutIDs J) (Cover.actual J)

variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    {p : ∀ x, Casing.Site (I x) → Point} {f : ∀ x, Skin (I x) → Face}
    (b : ∀ x, Rows (chart (I x)) (p x ∘ Casing.sew (I x)) (f x))
    (a : VectorData (family s (fun x => Casing.Site (I x))) (fun y => point (p y.1 y.2)))

include h ord b a

theorem material_read :
    PageData (Computes.extend s (names I)) (fun y => f y.1 y.2) := by
  have k (c : Corner) :
      VectorData (Computes.extend s (names I)) (fun y => point (c.get (f y.1 y.2))) := by
    simp only [fun x => (b x).reads]
    let j := fun y : Sigma (fun x => Skin (I x)) =>
      (⟨y.1,Casing.siteIDs (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Site (I x)))
    exact Output.vector_lift a j ((Computes.outer s (names I)).pair (site_names h ord c))
  exact ⟨k .apex,k .lo,k .hi⟩

def full_plan : Output.Plan s (fun x => Skin (I x)) f
    (fun x => terminal (b x).linkage (f x)) :=
  plan (tree:=fun x => (Cover.net (I x)).toRooted)
    (L:=fun x => (b x).linkage)
    (source h ord (f:=f) (material_read h ord b a))
    (paired (P:=fun x => Cover.net (I x)) (D:=fun x => chart (I x))
      (p:=fun x => p x ∘ Casing.sew (I x)) (f:=f)
      (hinges h ord) (skin_names h ord) (cut_names h ord) b (material_read h ord b a))

#print axioms full_plan
end TriangleTree.Book.Development.Address
