import ClearWire
namespace PairedInteger
open Complexity ConvexUnfolding Bridge.GateInit ExplicitFile
open TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {a b : X → ℕ}

theorem multiply_bits (f : Computes s (fun x => digits (a x))) (g : Computes s (fun x => digits (b x))) :
    Computes s (fun x => digits (a x * b x)) := by
  apply (((f.pair g).map Times_time).map canonical_poly).change
  intro x
  rw [canonical_eq,Times_val,digits_value,digits_value]

theorem quotient_bits (f : Computes s (fun x => digits (a x))) (g : Computes s (fun x => digits (b x))) :
    Computes s (fun x => digits (a x / b x)) := by
  apply (((f.pair g).map quotientWord_polyTime).map canonical_poly).change
  intro x
  rw [canonical_eq,quotientWord_pair,quotient_value,digits_value,digits_value]

theorem fold_value (ns : List ℕ) (u : Word) :
    value ((ns.map digits).foldl (fun w b => Times (pairWords w b)) u) = value u * ns.prod := by
  induction ns generalizing u with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.foldl_cons,ih,Times_val,digits_value,List.prod_cons,mul_assoc]

theorem product_bits {ns : X → List ℕ}
    (t : Computes s (fun x => encodeList ((ns x).map digits))) :
    Computes s (fun x => digits (ns x).prod) := by
  have p := foldWord_polyTime Times Times_time 1 0 Times_size
  apply ((((Computes.const s (digits 1)).pair t).map p).map canonical_poly).change
  intro x
  rw [canonical_eq,foldWord_spec,fold_value,digits_value,one_mul]

#print axioms product_bits
end PairedInteger
