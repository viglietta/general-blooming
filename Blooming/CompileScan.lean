import CoordRegisters
import SourceSpaceRead

namespace FiniteDrawing.Compile.Scan
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit Bridge.SourceSpace
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionF.RegisteredListFold (encodeList pairWords_ne_nil)
open FreeNet.Physical

def op (w : Word) : Op := (w.tail.headD false,w.tail.tail.headD false,w.tail.tail.tail.headD false)
def tag (w : Word) : Word :=
  if w.headD false then [true,(op w).1,(op w).2.1,(op w).2.2] else [false,(op w).1]
def data (w : Word) := if w.headD false then w.tail.tail.tail.tail else w.tail.tail
def left (w : Word) := firstWord (data w)
def right (w : Word) := secondWord (data w)
def good (w : Word) := decide (w = tag w ++ pairWords (left w) (right w))
def next (x rest : Word) :=
  if x.headD false then pairWords (left x) (pairWords (right x) rest) else rest

def tick (c x rest : Word) :=
  if good x then pairWords (true::c) (next x rest) else []
def raw (w : Word) :=
  if decide (secondWord w = []) then w
  else tick (firstWord w) (firstWord (secondWord w)) (secondWord (secondWord w))
def step (w : Word) := (raw w).take w.length

theorem data_poly : PolyTime data :=
  cond_poly polyTime_id (tail_poly (tail_poly (tail_poly (tail_poly polyTime_id))))
    (tail_poly (tail_poly polyTime_id))
theorem tag_poly : PolyTime tag := by
  have a := tail_poly polyTime_id
  have b := tail_poly a
  exact cond_poly polyTime_id
    (cat_poly (const_poly [true]) (cat_poly (head_poly a)
      (cat_poly (head_poly b) (head_poly (tail_poly b)))))
    (cat_poly (const_poly [false]) (head_poly a))
theorem good_poly : PolyTime (fun w => [good w]) :=
  eq_poly polyTime_id (cat_poly tag_poly (pair_poly (fp data_poly) (sp data_poly)))
theorem raw_poly : PolyTime raw := by
  have a := sp polyTime_id
  have x := fp a
  have b := sp a
  have u : PolyTime (fun w => next (firstWord (secondWord w)) (secondWord (secondWord w))) :=
    cond_poly x (pair_poly (fp (data_poly.comp x)) (pair_poly (sp (data_poly.comp x)) b)) b
  apply branch (eq_poly a (const_poly [])) polyTime_id
  exact branch (good_poly.comp x) (pair_poly (cat_poly (const_poly [true]) (fp polyTime_id)) u)
    (const_poly [])
theorem step_poly : PolyTime step := take_poly raw_poly polyTime_id
theorem limit (w : Word) : (step w).length ≤ w.length := by simp [step]

def state (n : ℕ) (ws : List Word) := pairWords (ones n) (encodeList ws)
def scan (w : Word) := iter step w.length (state 0 [w])
theorem scan_poly : PolyTime scan :=
  iterateWith_polyTime step (fun w => state 0 [w]) (fun w => w)
    (iterateWord_polyTime_of_nonexpanding step step_poly limit)
    (pair_poly (const_poly _) (pair_poly polyTime_id (const_poly []))) polyTime_id

theorem raw_cons (c : ℕ) (w : Word) (ws : List Word) :
    raw (state c (w::ws)) = tick (ones c) w (encodeList ws) := by
  simp [raw,state,encodeList,pairWords_ne_nil]

theorem good_eq {w : Word} (h : good w = true) :
    w = tag w ++ pairWords (left w) (right w) := of_decide_eq_true h

theorem next_len {w : Word} (h : good w = true) (t : Word) :
    2 + (next w t).length ≤ (pairWords w t).length := by
  have e := congrArg List.length (good_eq h)
  rw [List.length_append,pairWords_length] at e
  rw [pairWords_length]
  unfold tag at e
  unfold next
  split <;> simp_all only [ite_true,List.length_cons,List.length_nil,pairWords_length] <;> omega

theorem step_cons (c : ℕ) (w : Word) (ws : List Word) :
    step (state c (w::ws)) = tick (ones c) w (encodeList ws) := by
  rw [step,raw_cons]
  apply List.take_of_length_le
  rw [state,encodeList,pairWords_length,tick]
  split
  next h =>
    have u := next_len h (encodeList ws)
    rw [pairWords_length,List.length_cons]
    omega
  next => simp

theorem scan_nil (k c : ℕ) : iter step k (state c []) = state c [] := by
  have e : step (state c []) = state c [] := by simp [step,raw,state,encodeList]
  induction k with
  | zero => rfl
  | succ n ih => rw [iter_succ,e,ih]

theorem scan_bad (k : ℕ) : iter step k [] = [] := by
  induction k with
  | zero => rfl
  | succ n ih => rw [iter_succ,show step [] = [] by simp [step],ih]

#print axioms scan_poly
#print axioms step_cons
end FiniteDrawing.Compile.Scan
