import SourceEmitHard
import SourceSpace

namespace FreeNet.Source.Table
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length)
open SectionI.Reg (rangeW rangeW_polyTime)
open Bridge.Emit (ones concat concat_spec concat_poly)
open Wire

def room (n : Nat) := (3*n+5)*(n+1)

theorem room_poly : PolynomialBound room := by
  have id := PolynomialBound.identity
  exact (((PolynomialBound.constant 3).mul id).add (PolynomialBound.constant 5)).mul
    (id.add (PolynomialBound.constant 1))

theorem source_bound {n : Nat} (I : SingleCut.Instance n) :
    (NCLWord.encode I).length < room (wiring I).length := by
  have a := encodeList_length (I.problem.variables.map fun i => startWord I (.inl i))
  have b := encodeList_length ((List.finRange I.problem.cnf.length).map (blockSpec I))
  have v : I.problem.variables.length = n+2 := by
    simp [SingleCut.Instance.problem,SingleCut.Instance.vars]
  have c : I.nodes.length ≤ I.problem.cnf.length := by
    have h (xs : List (SingleCut.Marked.Node (Fin n))) :
        xs.length ≤ (SingleCut.Marked.formula xs).length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        cases x <;> simp [SingleCut.Marked.formula,SingleCut.Marked.clauses] at ih ⊢ <;> omega
    simp [SingleCut.Instance.problem,SingleCut.Marked.gate]
    have := h I.nodes
    omega
  rw [List.length_map,v] at a
  rw [List.length_map,List.length_finRange] at b
  have hn : n ≤ (wiring I).length := by rw [wiring,pairWords_length]; omega
  have hk : I.nodes.length ≤ (wiring I).length := by rw [wiring,pairWords_length]; omega
  have prod := Nat.mul_le_mul (show 3*n+5 ≤ 3*(wiring I).length+5 by omega) hk
  rw [room,Nat.mul_succ]
  have := (NCLWord.lengths I).2.2
  omega

def copies (w : Word) := w ++ (w ++ (w ++ ones 5))
def rows (w : Word) := rangeW (ones (w.length+1))
def pad := concat firstWord copies rows

theorem pad_poly : PolyTime pad := by
  have c : PolyTime copies := cat_poly polyTime_id (cat_poly polyTime_id
    (cat_poly polyTime_id (const_poly _)))
  have r : PolyTime rows := polyTime_comp (g:=rangeW) (f:=fun x => ones (x.length+1)) rangeW_polyTime
    (repeat_poly true (cat_poly (const_poly [false]) polyTime_id))
  exact concat_poly firstWord_polyTime c r

theorem pad_length (w : Word) : (pad w).length = room w.length := by
  have e (xs : List Word) :
      (xs.flatMap (fun x => firstWord (pairWords (copies w) x))).length =
        (3*w.length+5)*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,firstWord_pair,List.length_cons,Nat.mul_succ]
      simp only [copies,List.length_append,Emit.ones_length]
      omega
  rw [pad,concat_spec firstWord copies rows w _ (Emit.range_spec (w.length+1)),e,List.length_map,List.length_range]
  rfl

end FreeNet.Source.Table
