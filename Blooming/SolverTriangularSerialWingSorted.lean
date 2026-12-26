import SolverTriangularSerialWingOrderSpots
import SolverTriangularSerialWingPlanRead

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem rowPlaces (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
    {i : ∀ x, A (I x)} (u : Computes s (fun x => code (i x))) :
    Listed s (fun x => rowPlace (I x) (i x)) := by
  let t := labels (fun x => B (I x))
  have z := occupied_read (h.weaken t) (fun y => ord y.1) (i:=fun y => i y.1) (j:=fun y => y.2)
    (u.weaken t) (Computes.inner s t)
  exact (Serial.board h).2.1.subtype (fun x => occupied (I x) (plan (I x)) (i x)) z.run

theorem colPlaces (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
    {j : ∀ x, B (I x)} (v : Computes s (fun x => code (j x))) :
    Listed s (fun x => colPlace (I x) (j x)) := by
  let t := labels (fun x => A (I x))
  have z := occupied_read (h.weaken t) (fun y => ord y.1) (i:=fun y => y.2) (j:=fun y => j y.1)
    (Computes.inner s t) (v.weaken t)
  exact (Serial.board h).1.subtype (fun x i => occupied (I x) (plan (I x)) i (j x)) z.run

variable {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
  {b : ∀ x, rowPlace (I x) (i x)} {a : ∀ x, colPlace (I x) (j x)}
  (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Policy (I x))
  (u : Computes s (fun x => code (i x))) (v : Computes s (fun x => code (j x)))

include h ord

include u in
theorem rowIndex_read (z : Computes s (fun x => code (b x).val)) :
    Count s (fun x => (rowIndex (I x) (i x) (b x)).val) :=
  compress_read (rowPlaces h ord (i:=i) u) (fun x => rowKey (I x) (i x))
    (rowKey_read h i) (i:=b) z

include v in
theorem colIndex_read (z : Computes s (fun x => code (a x).val)) :
    Count s (fun x => (colIndex (I x) (j x) (a x)).val) :=
  compress_read (colPlaces h ord (j:=j) v) (fun x => colKey (I x) (j x))
    (colKey_read h j) (i:=a) z

include u in
theorem rowAddress (z : Count s (fun x => (rowIndex (I x) (i x) (b x)).val)) :
    Computes s (fun x => code (b x).val) :=
  decompress_read (rowPlaces h ord (i:=i) u) (fun x => rowKey (I x) (i x))
    (rowKey_read h i) (i:=b) z

include v in
theorem colAddress (z : Count s (fun x => (colIndex (I x) (j x) (a x)).val)) :
    Computes s (fun x => code (a x).val) :=
  decompress_read (colPlaces h ord (j:=j) v) (fun x => colKey (I x) (j x))
    (colKey_read h j) (i:=a) z

#print axioms rowAddress
#print axioms colAddress

end TriangleTree.Comparisons.Wing
