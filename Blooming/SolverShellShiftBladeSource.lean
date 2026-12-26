import SolverShellShiftCellSource
import SolverShellShiftBladeShape

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ} {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (a : Scalar s r) (d : Scalar s D)
include h a d

theorem readBladeL (u : Computes s (fun x => Serial.code (l x))) :
    BladeData s (r:=r) (fun x => ((schedule ord x).board (S x)).leftStrip (l x)) := by
  have z := addressBook h
  have t := z.rowNum (fun x => (ord x).blocks) (l:=l) u
  refine ⟨row (Z:=schedule ord) (l:=l) S a t,?_,z.cols,?_⟩
  · exact (Flag.yes s).iff fun _ => iff_of_true trivial rfl
  intro Y w f g k v
  exact readCellL (I:=fun y => I (f y)) (l:=fun y => l (f y)) (k:=k)
    (h.lift f g) (fun y => ord (f y)) (fun y => S (f y)) (a.lift f g) (d.lift f g)
    (u.lift f g) v

theorem readBladeR (v : Computes s (fun x => Serial.code (k x))) :
    BladeData s (r:=r) (fun x => ((schedule ord x).board (S x)).rightStrip (k x)) := by
  have z := addressBook h
  have t := z.colNum (fun x => (ord x).blocks) (k:=k) v
  refine ⟨col (Z:=schedule ord) (k:=k) S a t,?_,z.rows,?_⟩
  · exact (Flag.no s).iff fun _ => iff_of_false id (by change ¬ (-1:ℝ) = 1; norm_num)
  intro Y w f g l u
  exact readCellR (I:=fun y => I (f y)) (l:=l) (k:=fun y => k (f y))
    (h.lift f g) (fun y => ord (f y)) (fun y => S (f y)) (a.lift f g) (d.lift f g)
    u (v.lift f g)

theorem shapeL (u : Computes s (fun x => Serial.code (l x))) :
    ShapeData s (fun x => (((schedule ord x).board (S x)).bladeL (l x)).poly)
      (fun x => (((schedule ord x).board (S x)).bladeL (l x)).edge) :=
  (readBladeL (l:=l) h ord S a d u).shape

theorem shapeR (v : Computes s (fun x => Serial.code (k x))) :
    ShapeData s (fun x => (((schedule ord x).board (S x)).bladeR (k x)).poly)
      (fun x => (((schedule ord x).board (S x)).bladeR (k x)).edge) :=
  (readBladeR (k:=k) h ord S a d v).shape

#print axioms shapeL
#print axioms shapeR
end FreeNet.Distributed.Twelve.ShellScale.Code
