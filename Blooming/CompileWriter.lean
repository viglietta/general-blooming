import CompileRoute
import CompileLiteral
import CompileSequence

namespace FiniteDrawing.Compile.Walk
open Complexity ConvexUnfolding Bridge.GateInit Bridge.SourceSpace
open Bridge.Emit (ones ones_length)
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open FreeNet.Physical
open Register (count)
open Serial

def suffix (f p : Word) := operator f (p ++ ones 1)
  (p ++ ones 1 ++ Scan.size (Scan.left f)) p ++ [true,true]
def output (f i p : Word) :=
  if f.headD false then
    if decide (i = last f) then suffix f p else beginNode 4
  else literal f p
def readAt (w : Word) :=
  output (firstWord w) (firstWord (secondWord w)) (secondWord (secondWord w))
def prepare (w : Word) :=
  pack (firstWord (firstWord w)) (secondWord w) (secondWord (firstWord w))
def tokenAt (w : Word) := readAt (seek (prepare w))
def writer := blocks (fun w => width (firstWord w)) tokenAt

theorem suffix_poly {f p : Word → Word} (a : PolyTime f) (b : PolyTime p) :
    PolyTime (fun w => suffix (f w) (p w)) := by
  have u := cat_poly b (const_poly (ones 1))
  exact cat_poly (operator_poly a u (cat_poly u (Scan.size_poly.comp (left_poly.comp a))) b)
    (const_poly _)
theorem readAt_poly : PolyTime readAt := by
  have a := fp polyTime_id
  have b := fp (sp polyTime_id)
  have c := sp (sp polyTime_id)
  exact cond_poly a (branch (eq_poly b (last_poly.comp a)) (suffix_poly a c)
    (const_poly _)) (literal_poly a c)
theorem prepare_poly : PolyTime prepare :=
  pack_poly (fp firstWord_polyTime) secondWord_polyTime (sp firstWord_polyTime)
theorem writer_poly : PolyTime writer :=
  blocks_poly (width_poly.comp firstWord_polyTime)
    (readAt_poly.comp (seek_poly.comp prepare_poly))

def piece (f : Formula) (p k i : ℕ) := readAt (iter step k (state f i p))
def series (f : Formula) (p k : ℕ) := gather (piece f p k) (span f)
theorem writer_at (f : Formula) (p : ℕ) :
    writer (pairWords f.code (ones p)) = series f p f.code.length := by
  have e (i : Fin (span f)) :
      tokenAt (pairWords (pairWords f.code (ones p)) (ones i.val)) =
      piece f p f.code.length i.val := by
    simp only [tokenAt,prepare,firstWord_pair,secondWord_pair,seek,pack,piece,state]
  have d : width (firstWord (pairWords f.code (ones p))) = ones (span f) := by
    rw [firstWord_pair,width_ok]
  rw [writer,blocks_spec (fun w => width (firstWord w)) tokenAt
    (pairWords f.code (ones p)) (span f) d (fun i => piece f p f.code.length i.val) e,
    series,gather,← Bridge.Emit.range_fin,List.flatMap_map]

theorem read_state (f i p) : readAt (state f i p) = output f.code (ones i) (ones p) := by
  simp only [readAt,state,pack,firstWord_pair,secondWord_pair]

variable (o : Op) (l r : Formula) (p k : ℕ)
local notation "t" => Formula.node o l r
theorem read_node (i : ℕ) (h : i ≠ 1+span l+1+span r) :
    readAt (state t i p) = beginNode 4 := by
  rw [read_state,output,ite_eq_left (by rfl),last_ok,ite_eq_right (ne_ones h)]
theorem series_node :
    series t p (k+1) =
      beginNode 4 ++ series l (p+1) k ++ beginNode 4 ++ series r (p+1+count l) k ++
      suffix (t).code (ones p) := by
  unfold series
  rw [span_node]
  apply split_gather
  · rw [piece,start,read_node o l r p _ (by omega)]
  · intro i hi
    rw [piece,iter_succ,go_left o l r p _ hi,piece]
  · rw [piece,middle,read_node o l r p _ (by omega)]
  · intro i hi
    rw [piece,iter_succ,go_right o l r p _ hi,piece]
  · rw [piece,finish,read_state,output,ite_eq_left (by rfl),last_ok,
      ite_eq_left (decide_eq_true rfl)]

theorem series_literal (s : Bool) (a b : Word) :
    series (.literal s a b) p k = literal (Formula.literal s a b).code (ones p) := by
  have e : span (.literal s a b) = 1 := rfl
  rw [series,e,gather_succ,piece,start,read_state]
  simp [gather,output,Formula.code,List.headD]

#print axioms writer_poly
#print axioms series_node
end FiniteDrawing.Compile.Walk
