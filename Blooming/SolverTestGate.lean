import SolverParse
import SolverShortExtra
import SolverStack
import SolverSigns

namespace Bridge.Workspace.TestGate
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec

def code (f : Formula) := f.toData.toBits
def list (l : List Term) := (Data.l (l.map Term.toData)).toBits

def tag : Formula → ℕ
  | .falsum => 0
  | .eqZero _ => 1
  | .ltZero _ => 2
  | .not _ => 3
  | .and _ _ => 4
  | .or _ _ => 5

def left : Formula → Formula
  | .not f | .and f _ | .or f _ => f
  | f => f

def right : Formula → Formula
  | .and _ g | .or _ g => g
  | f => f

def leaf : Formula → Word
  | .eqZero p | .ltZero p => list [p]
  | _ => list []

def join (a b : Word) := a.take a.tail.length ++ b.tail

def combine (f : Formula) (a b : Word) :=
  if tag f < 3 then leaf f else if tag f = 3 then a else join a b

theorem join_list (l r : List Term) : join (list l) (list r) = list (l ++ r) := by
  have split (l : List Term) :
      list l = (false :: ((l.map Term.toData).map Data.toBits).flatten) ++ [true] := by
    rw [list,Data.toBits_l,List.cons_append]
  have top (w : Word) : (w ++ [true]).take (w ++ [true]).tail.length = w := by
    rw [List.length_tail,List.length_append]
    simp
  rw [join,split l,top]
  simp [list,Data.toBits_l]

theorem join_small (a b : Word) : (join a b).length ≤ a.length + b.length := by
  simp only [join,List.length_append,List.length_take,List.length_tail]
  omega

private theorem source : Space code (fun f : Formula => f.toData.toBits) := Space.id _

theorem tag_space : Short code tag := by
  apply (source.childData 0).dataLength.change
  intro f
  cases f <;> simp [Formula.toData,unary,tag]

theorem left_space : Space code (code ∘ left) := by
  apply ((tag_space.lt_bit (Short.const code 3)).cond source (source.childData 1)).change
  intro f
  cases f <;> simp [Formula.toData,tag,code,left]

theorem right_space : Space code (code ∘ right) := by
  apply ((tag_space.lt_bit (Short.const code 4)).cond source (source.childData 2)).change
  intro f
  cases f <;> simp [Formula.toData,tag,code,right]

theorem leaf_space : Space code leaf := by
  have nil : Space code (fun _ => list []) := Space.poly (const_poly _)
  have atom := ((Space.poly (const_poly [false])).cat
    (source.childData 1)).cat (Space.poly (const_poly [true]))
  apply ((tag_space.lt_bit (Short.const code 3)).cond
    (tag_space.zero_bit.cond nil atom) nil).change
  intro f
  cases f <;> simp [Formula.toData,tag,leaf,list,Data.toBits_l]

def ctx (z : Formula × Word × Word) := pairWords (code z.1) (pairWords z.2.1 z.2.2)

theorem combine_space : Space ctx (fun z => combine z.1 z.2.1 z.2.2) := by
  have f : Space ctx (fun z => code z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have ab : Space ctx (fun z => pairWords z.2.1 z.2.2) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have a : Space ctx (fun z => z.2.1) :=
    (ab.map firstWord_polyTime).change fun _ => firstWord_pair _ _
  have b : Space ctx (fun z => z.2.2) :=
    (ab.map secondWord_polyTime).change fun _ => secondWord_pair _ _
  have cat : Space ctx (fun z => join z.2.1 z.2.2) :=
    (a.map (take_poly polyTime_id (Emit.tail_poly polyTime_id))).cat
      (b.map (Emit.tail_poly polyTime_id))
  have t := tag_space.lift Prod.fst f
  have three := Short.const ctx 3
  apply ((t.lt_bit three).cond (leaf_space.lift Prod.fst f)
    ((t.eq_bit three).cond a cat)).change
  intro z
  simp [combine]

#print axioms leaf_space
#print axioms combine_space
end Bridge.Workspace.TestGate
