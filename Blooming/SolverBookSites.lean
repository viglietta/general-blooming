import SolverBookCharge
import SolverSampleCharts

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (lo : r^2 ≤ δ) (i : A I) (j : B I)
    {P Q : V}

private theorem row_match (b : Box) (δ : ℝ) :
    @ite Prop (b = none) (Classical.propDecidable _) ((Profile.profiles δ b).1 = Profile.wide δ ∧ sndBand b = full)
      ((Profile.profiles δ b).1 = Profile.band (sndBand b) (fstBand b)) := by
  rcases b with _|⟨a,b⟩ <;> simp [Profile.profiles,sndBand,fstBand]

private theorem col_match (b : Box) (δ : ℝ) :
    @ite Prop (b = none) (Classical.propDecidable _) ((Profile.profiles δ b).2 = Profile.wide δ ∧ fstBand b = full)
      ((Profile.profiles δ b).2 = Profile.band (fstBand b) (sndBand b)) := by
  rcases b with _|⟨a,b⟩ <;> simp [Profile.profiles,sndBand,fstBand]

include lo

theorem row_field (p : (rowChart S T w i).contains P) :
    Field .left r (orderL I i).val (orderR I j).val (sndBand (entry I i j)) (entry I i j = none) P := by
  have bb := (Distributed.rect_bands (padded I) (selector I) (Twelve.marked I) i j).2
  have a := (orderL I i).isLt
  have b := Attach.bounds T (orderR I j).isLt
  refine blade p (endpoint (Attach.rows I) S .left a (front_edge .left _) _ bb b)
    (endpoint (Attach.rows I) S .left a (back_edge .left _) _ bb b) ?_
  intro k
  rw [rowSample]
  let v := Fin.cast (rowLen i) k
  let site := rowSite i (cell v)
  refine sample (j:=(orderR I site).val) (e:=fstBand (entry I i j)) S.toSmall (Fits.station i site w).1
    (upper v) bb ?_ lo
  intro e
  have eq : site = j := (orderR I).injective (Fin.ext e)
  change @ite Prop (entry I i j = none) (Classical.propDecidable _)
      ((Profile.station δ i site).1 = Profile.wide δ ∧ sndBand (entry I i j) = full)
      ((Profile.station δ i site).1 = Profile.band (sndBand (entry I i j)) (fstBand (entry I i j)))
  rw [eq]
  exact row_match _ _

theorem col_field (q : (colChart S T w j).contains Q) :
    Field .right r (orderR I j).val (orderL I i).val (fstBand (entry I i j)) (entry I i j = none) Q := by
  have bb := (Distributed.rect_bands (padded I) (selector I) (Twelve.marked I) i j).1
  have a := (orderR I j).isLt
  have b := Attach.bounds S (orderL I i).isLt
  refine blade q (endpoint (Attach.cols I) T .right a (front_edge .right _) _ bb b)
    (endpoint (Attach.cols I) T .right a (back_edge .right _) _ bb b) ?_
  intro k
  rw [colSample]
  let v := Fin.cast (colLen j) k
  let site := colSite j (cell v)
  refine sample (j:=(orderL I site).val) (e:=sndBand (entry I i j)) T.toSmall (Fits.station site j w).2
    (upper v) bb ?_ lo
  intro e
  have eq : site = i := (orderL I).injective (Fin.ext e)
  change @ite Prop (entry I i j = none) (Classical.propDecidable _)
      ((Profile.station δ site j).2 = Profile.wide δ ∧ fstBand (entry I i j) = full)
      ((Profile.station δ site j).2 = Profile.band (fstBand (entry I i j)) (sndBand (entry I i j)))
  rw [eq]
  exact col_match _ _

#print axioms row_field
#print axioms col_field
end TriangleTree.Book.Clear
