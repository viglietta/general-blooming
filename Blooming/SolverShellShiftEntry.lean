import SolverShellShiftStrip

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r D : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}

theorem frontScale (h : Computes s (fun x => Source.Wire.wiring (I x))) :
    Scalar s (fun x => front (bound (I x))) :=
  (Scalar.written (v:=frontLiteral) front_cost id |>.lift
    (fun x => Source.Wire.wiring (I x)) h).change fun _ => front_exact _

theorem leverScale (h : Computes s (fun x => Source.Wire.wiring (I x))) :
    Scalar s (fun x => lever (bound (I x))) :=
  (Scalar.written (v:=leverLiteral) lever_cost id |>.lift
    (fun x => Source.Wire.wiring (I x)) h).change fun _ => lever_exact _

variable (S : ∀ x, Scale (I x) (r x) (D x))

theorem row (a : Scalar s r) (h : Count s (fun x => (Z x).rowNum (l x))) :
    RailData s (r:=r) (fun x => ((Z x).board (S x)).row (l x)) :=
  RailData.station (a:=fun _ => 1) (n:=fun x => (Z x).rowNum (l x))
    (fun x => (S x).left) (by intro; norm_num) (fun _ => place_pos _ _) (fun _ => place_le _ _)
    a (Scalar.one s) h

theorem col (a : Scalar s r) (h : Count s (fun x => (Z x).colNum (k x))) :
    RailData s (r:=r) (fun x => ((Z x).board (S x)).col (k x)) :=
  RailData.station (a:=fun _ => -1) (n:=fun x => (Z x).colNum (k x))
    (fun x => (S x).right) (by intro; norm_num) (fun _ => place_pos _ _) (fun _ => place_le _ _)
    a (Scalar.one s).neg h

theorem offset (a : Scalar s r) (b : Scalar s D)
    (level : Count s (fun x => (Z x).level (l x) (k x)))
    (flag : Computes s (fun x => [decide ((Z x).P.guard (l x) (k x))])) :
    Scalar s (fun x => ((Z x).board (S x)).shift (l x) (k x)) := by
  have u := (Scalar.level a b level).div (Scalar.numeral s 40)
  have v := ((Scalar.numeral s 3).div (Scalar.numeral s 128)).neg.mul (a.pow 44)
  apply (Scalar.choose flag u v).change
  intro x
  by_cases h : (Z x).P.guard (l x) (k x)
  · simp only [h,decide_true,List.headD,ite_true,Board.shift]
    rfl
  · simp only [h,decide_false,List.headD,Bool.false_eq_true,ite_false,Board.shift]
    rfl

#print axioms row
#print axioms col
#print axioms offset
end FreeNet.Distributed.Twelve.ShellScale.Code
