import SolverBitBound
import SolverMotion

namespace FiniteDrawing.Compile
open Complexity ConvexUnfolding SaddleShell Bridge.GateInit
open Bridge.Emit (ones)
open SectionE.RegisteredPairMaps
open Serial (blocks_poly blocks_spec)
open FiniteZero.Reciprocal (limit)
open Signs (tests)

private theorem flat_length {α : Type} (l : List α) (k : ℕ) :
    l.flatMap (fun _ => ones k) = ones (l.length*k) := by
  induction l with
  | nil => simp [ones]
  | cons a l ih =>
    rw [List.flatMap_cons,ih,Indexed.ones_add,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem unary_product {f g : Word → ℕ}
    (a : PolyTime (fun w => ones (f w))) (b : PolyTime (fun w => ones (g w))) :
    PolyTime (fun w => ones (f w * g w)) := by
  apply polyTime_congr _ (blocks_poly a (b.comp firstWord_polyTime))
  intro w
  rw [blocks_spec _ _ _ (f w) rfl (fun _ => ones (g w)) (by intro i; simp),
    flat_length,List.length_finRange]

variable (r : ContactPolicy) (s : Bool)

def padding (w : Word) := (compile r s w).length * ((compile r s w).length + 4)

theorem padding_poly : PolyTime (fun w => ones (padding r s w)) := by
  have a : PolyTime (fun w => ones (compile r s w).length) := repeat_poly true (compile_poly r s)
  unfold padding
  apply unary_product a
  exact polyTime_congr (fun _ => Indexed.ones_add _ _) (cat_poly a (const_poly (ones 4)))

theorem padding_ok (x : Binary.File) :
    let d := (pointQuery x r s).space
    Signs.width (d.dimension+(tests d.formula).length) (limit d.formula)
      ≤ padding r s (Binary.code x) :=
  (Signs.width_word x r s).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) 4))

#print axioms unary_product
#print axioms padding_poly
#print axioms padding_ok
end FiniteDrawing.Compile
