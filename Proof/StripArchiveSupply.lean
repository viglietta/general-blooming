import StripArchiveMachine
import StripArchiveError
import StripSocketLines
import StripPositiveWeld
import StripPositiveSeedAll
import StripTopologyBrace
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift err det residual meet lift_len)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (rootPlane normalBits carryPlanes)
open SaddleMount.Develop (applyPath)
open SaddleMount.Strip.Positive (sep sep_nonneg triangle)
open Socket (Near RowFit LineFit weight fixed CornerFit movement asV)
open ShellScale (tiny tiny_pos tiny_anti)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {m l j : ℕ} {J : SingleCut.Instance m}


theorem Planned.table (f : Planned J l j) : Table J j l := by
  have u : Fitted J l j := f.line
  refine ⟨f.level,f.transverse u,f.strict u,f.error u,?_,panel_seed f.level⟩
  rintro i (a|b) h
  · exact Track.spine_weld (f.transverse u) i a h
  exact blade_attachment J j b h

def places (J : SingleCut.Instance m) (l : ℕ) :=
  sufficient J l + (lineBits J l + 6*rawBits J + 6)

theorem always (J : SingleCut.Instance m) :
    Table J (places J (lowerLevel J)) (lowerLevel J) :=
  Planned.table ⟨⟨le_rfl,Nat.le_add_right _ _⟩,Nat.le_add_left _ _⟩

open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open TriangleTree.SmallTest (request)

theorem places_time {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {l : X → ℕ} (a : Start s I) (p : Tally s l) : Tally s (fun x => places (I x) (l x)) := by
  have h := bound_tally a
  have c := ((Measured.error_time a p).add ((Tally.const s 3).mul h)).add (Tally.const s 4)
  have z := (c.add ((Tally.const s 7).mul h)).add (Tally.const s 4)
  have r : Tally s (fun x => rawBits (I x)) :=
    (((Tally.length a.file).add ((Tally.const s 10).mul a.width.sourceBits)).add
      a.count_all).add (Tally.const s 32)
  exact (sufficient_time a p).add ((z.add ((Tally.const s 6).mul r)).add (Tally.const s 6))

theorem supplied : Supply := by
  have a : Start request (fun x : NCLWord.Input => x.2) := Computes.source _
  exact ⟨_,_,places_time a (lower_time a),fun x => always x.2⟩

#print axioms Planned.table
#print axioms supplied
end PairedInteger.Strip.Topology
end
