import SolverBookAddressCut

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
open Blade.Joint (Corner)
open Jacket
open Clear.Order.Layout (indices Span rep upper)

include h ord

theorem sewn_codes :
    Read (A:=fun x => Cover.Outer (I x) × Bool) s
      (fun x i => code (Casing.sew (I x) (.inr i))) := by
  let D := fun x => Cover.Outer (I x) × Bool
  let k := fun y : Sigma D => (⟨y.1,y.2.1⟩ : Sigma (fun x => Cover.Outer (I x)))
  have m : Computes (family s D) (fun y => pairWords (code y.2.1) [y.2.2]) :=
    Computes.inner s (labels D)
  have l := (Computes.outer s (labels D)).pair m.fst
  have r := (direction h ord).lift k l
  have a := r.choose (Computes.const _ [false]) (Computes.const _ [true])
  have b := m.snd.choose ((edge_names h ord true).lift k l) ((edge_names h ord false).lift k l)
  apply (a.pair b).change
  rintro ⟨x,p,v⟩
  have z (b j : Bool) :
      pairWords (if b then [false] else [true])
        (if j then code (Casing.edgeIDs (I x) p true)
          else code (Casing.edgeIDs (I x) p false)) =
        code (!b,Casing.edgeIDs (I x) p j) := by cases j <;> cases b <;> rfl
  exact z (Cover.select (I x) p).1 v

theorem site_list :
    Listed s (fun x => Casing.Site (I x)) := (Listed.bool s).prod (identifiers h ord)

theorem sew_codes :
    Read (A:=fun x => Casing.Cut (I x)) s (fun x i => code (Casing.sew (I x) i)) :=
  either (s:=s) (A:=fun x => Casing.Site (I x)) (B:=fun x => Cover.Outer (I x) × Bool)
    (fun x i => code (Casing.sew (I x) i))
    (Computes.inner s (labels (fun x => Casing.Site (I x)))) (sewn_codes h ord)

theorem site_names (c : Corner) :
    Read (A:=fun x => Cover.Skin (I x)) s
      (fun x i => code (Casing.siteIDs (I x) i c)) := by
  let k := fun y : Sigma (fun x => Cover.Skin (I x)) =>
    (⟨y.1,Casing.cutIDs (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Cut (I x)))
  exact (sew_codes h ord).lift k ((Computes.outer s (names I)).pair (cut_names h ord c))

#print axioms site_names
end TriangleTree.Book.Development.Address
