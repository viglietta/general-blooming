import SolverBookAddressPivot
import SolverBookAddressPort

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

open Comparisons Comparisons.Wing FanSample
open Growth
open Output (Tag Fans RowFan ColFan RowPages ColPages Body Boundary Supports Pages)
open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra)
open Balance.Zigzag (Cut)
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

abbrev names (I : ∀ x, SingleCut.Instance (n x)) := labels (fun x => Cover.Skin (I x))

def route {k : ℕ} (J : SingleCut.Instance k) (i : Cover.Skin J) :=
  climb (Cover.hinges J) i

include h ord

theorem hinges :
    Parents s (names I) (fun x => Cover.hinges (I x)) := by
  let D := fun x => Cover.Outer (I x)
  let Z := fun x => Rim.Core (Tag (I x))
  exact mount (s:=s) (A:=Z) (B:=D) (D:=fun _ _ => Fin 2)
    (T:=fun x => Rim.spine (Cover.drawing (I x)) (Cover.rear (I x)))
    (F:=fun _ _ => Rooted.line 1) (p:=fun x j => Rim.port (Cover.select (I x) j))
    (core h ord) (line _ _) (port h ord)

omit h ord in
theorem full {k : ℕ} (J : SingleCut.Instance k) :
    Function.Bijective (Serial.list (Cover.Skin J)).get :=
  ⟨List.nodup_iff_injective_get.mp (Serial.nodup _),
    fun i => List.mem_iff_get.mp (Serial.total i)⟩

theorem routes :
    Computes (Computes.extend s (names I))
      (fun y => Balanced.pack (names I y.1) (route (I y.1) y.2)) :=
  all (faces:=fun x => Serial.list (Cover.Skin (I x)))
    (hinges h ord) (fun x => full (I x)) (skin_list h ord).words

open Attach (PageData)
variable {f : ∀ x, Cover.Skin (I x) → Face}

theorem source (a : PageData (Computes.extend s (names I)) (fun y => f y.1 y.2)) :
    Source s (names I) (fun x => Serial.list (Cover.Skin (I x))) f :=
  ⟨fun x => full (I x),(skin_list h ord).words,a⟩

#print axioms hinges
#print axioms routes
#print axioms source
end TriangleTree.Book.Development.Address
