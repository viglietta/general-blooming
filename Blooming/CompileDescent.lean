import CompileOffsets

namespace FiniteDrawing.Compile.Walk
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit Bridge.SourceSpace
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open FreeNet.Physical

def span (f : Formula) := 2*Register.count f - 1
theorem pos (f : Formula) : 0 < Register.count f := by cases f <;> simp [Register.count]
theorem span_node (o l r) :
    span (.node o l r) = 1 + span l + 1 + span r + 1 := by
  have := pos l
  have := pos r
  unfold span
  rw [Register.count]
  omega

def width (f : Word) := (Scan.size f ++ Scan.size f).tail
def mid (f : Word) := ones 1 ++ width (Scan.left f)
def last (f : Word) := (width f).tail
def larger (i j : Word) := ((ones i.length).drop j.length).headD false
def pack (f i p : Word) := pairWords f (pairWords i p)
def child (f i p : Word) :=
  if larger i (mid f) then
    pack (Scan.right f) (i.drop (mid f).length).tail (p ++ ones 1 ++ Scan.size (Scan.left f))
  else pack (Scan.left f) i.tail (p ++ ones 1)
def next (f i p : Word) :=
  if decide (i = []) then pack f i p
  else if decide (i = mid f) then pack f i p
  else if decide (i = last f) then pack f i p
  else child f i p
def raw (w : Word) :=
  next (firstWord w) (firstWord (secondWord w)) (secondWord (secondWord w))
def step (w : Word) := (raw w).take w.length
def seek (w : Word) := iter step (firstWord w).length w

theorem left_poly : PolyTime Scan.left := fp Scan.data_poly
theorem right_poly : PolyTime Scan.right := sp Scan.data_poly
theorem width_poly : PolyTime width := tail_poly (cat_poly Scan.size_poly Scan.size_poly)
theorem mid_poly : PolyTime mid := cat_poly (const_poly _) (width_poly.comp left_poly)
theorem last_poly : PolyTime last := tail_poly width_poly
theorem larger_poly {i j : Word → Word} (a : PolyTime i) (b : PolyTime j) :
    PolyTime (fun w => [larger (i w) (j w)]) :=
  head_poly (drop_poly (repeat_poly true a) b)
theorem pack_poly {f i p : Word → Word} (a : PolyTime f) (b : PolyTime i) (c : PolyTime p) :
    PolyTime (fun w => pack (f w) (i w) (p w)) := pair_poly a (pair_poly b c)
theorem child_poly {f i p : Word → Word} (a : PolyTime f) (b : PolyTime i) (c : PolyTime p) :
    PolyTime (fun w => child (f w) (i w) (p w)) := by
  have m := mid_poly.comp a
  have l := left_poly.comp a
  have z := cat_poly c (const_poly (ones 1))
  exact branch (larger_poly b m)
    (pack_poly (right_poly.comp a) (tail_poly (drop_poly b m)) (cat_poly z (Scan.size_poly.comp l)))
    (pack_poly l (tail_poly b) z)
theorem raw_poly : PolyTime raw := by
  have a := fp polyTime_id
  have b := fp (sp polyTime_id)
  have c := sp (sp polyTime_id)
  have z := pack_poly a b c
  exact branch (eq_poly b (const_poly [])) z (branch (eq_poly b (mid_poly.comp a)) z
    (branch (eq_poly b (last_poly.comp a)) z (child_poly a b c)))
theorem step_poly : PolyTime step := take_poly raw_poly polyTime_id
theorem limit (w : Word) : (step w).length ≤ w.length := by simp [step]
theorem seek_poly : PolyTime seek :=
  iterateWith_polyTime step (fun w => w) firstWord
    (iterateWord_polyTime_of_nonexpanding step step_poly limit) polyTime_id firstWord_polyTime

theorem width_ok (f : Formula) : width f.code = ones (span f) := by
  rw [width,Scan.size_ok,Indexed.ones_add]
  simp [ones,span,two_mul]
theorem left_ok (o l r) : Scan.left (Formula.node o l r).code = l.code := by
  simp [Formula.code,Scan.left,Scan.data]
theorem right_ok (o l r) : Scan.right (Formula.node o l r).code = r.code := by
  simp [Formula.code,Scan.right,Scan.data]
theorem mid_ok (o l r) : mid (Formula.node o l r).code = ones (1+span l) := by
  rw [mid,left_ok,width_ok,Indexed.ones_add]
theorem last_ok (o l r) : last (Formula.node o l r).code = ones (1+span l+1+span r) := by
  rw [last,width_ok,span_node]
  simp [ones,List.replicate_succ]
theorem larger_ok (i j : ℕ) : larger (ones i) (ones j) = decide (j < i) := by
  rw [larger,ones_length,ones_length]
  simp only [ones,List.drop_replicate]
  cases h : i - j with
  | zero => simp [show ¬ j < i by omega]
  | succ k => simp [show j < i by omega,List.replicate_succ]

#print axioms seek_poly
end FiniteDrawing.Compile.Walk
