import GateTriPayload

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 125000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}
open TriangleTree.Deform

namespace Source
variable (v : Source)

theorem site_injective (f : NumericInput.Geometry v.I v.input v.e v.west v.east) :
    Function.Injective (locatedAt v.I v.vertex) := by
  obtain ⟨⟨⟨A,H,X,Y,U,W,ord,y,w,a⟩,localModel⟩,s,c,hs,hc,unit,t,r⟩ := f
  have inj : Function.Injective (fun i => (v.r i).val) := Fin.val_injective.comp v.r.injective
  obtain ⟨q,p,mark⟩ := indexed_grid v.I a ord y.ne' w.ne' inj (fun i => (v.r i).isLt) v.extent (v.e+1)
  have t' : Stance v.I v.grid v.west v.east := by
    rw [t,r]; exact p s c hs hc unit
  obtain ⟨g,z,a',rows⟩ := v.finished q t' mark
  exact (Attach.AxisChart.general_back (system v.I) g).one_to_one (markers v.I)

end Source
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
