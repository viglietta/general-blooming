import SolverParseHead
import SolverWalkTape
import CannyEncoding

namespace Bridge.Workspace.ETRParse
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec
open Emit (head_poly tail_poly)

theorem equal {X : Type} {s a b : X → Word} (h : Space s a) (g : Space s b) :
    Space s (fun x => [decide (a x = b x)]) :=
  ((h.pair g).map (eq_poly firstWord_polyTime secondWord_polyTime)).change
    (fun _ => by rw [firstWord_pair,secondWord_pair])

private def scan (d : Word) : Word → Word × Word
  | [] => ([],[])
  | b::v =>
    if d.headD false then
      let r := scan (if b then d.tail else true::d) v
      (b::r.1,r.2)
    else ([],b::v)

private theorem split_back (v d : Word) : (scan d v).1 ++ (scan d v).2 = v := by
  induction v generalizing d with
  | nil => rfl
  | cons b v ih =>
    rw [scan]
    split
    · exact congrArg (List.cons b) (ih _)
    · rfl

private theorem scan_empty (w : Word) : scan [] w = ([],w) := by cases w <;> rfl

private theorem scan_args (a : Data) (d v : Word) :
    scan (true::d) (Parse.args a.asList ++ v) =
      (Parse.args a.asList ++ (scan d v).1,(scan d v).2) := by
  induction a using Data.inductionL generalizing d v with
  | nil => rfl
  | cons a xs ha hs =>
    simp only [Data.l_asList,Parse.args_cons,Parse.toBits,List.cons_append,List.append_assoc] at hs ⊢
    rw [scan]
    simp only [List.headD_cons,↓reduceIte,Bool.false_eq_true,ha,hs]

def front (w : Word) := w.take 1 ++ (scan [true] w.tail).1
def rest (w : Word) := (scan [true] w.tail).2

theorem split_eq (w : Word) : front w ++ rest w = w := by
  rw [front,rest,List.append_assoc,split_back]
  cases w <;> rfl

theorem front_le (w : Word) : (front w).length ≤ w.length :=
  (Nat.le_add_right (front w).length (rest w).length).trans_eq
    (List.length_append.symm.trans (congrArg List.length (split_eq w)))

theorem rest_le (w : Word) : (rest w).length ≤ w.length :=
  (Nat.le_add_left (rest w).length (front w).length).trans_eq
    (List.length_append.symm.trans (congrArg List.length (split_eq w)))

@[simp] theorem front_data (d : Data) (v : Word) : front (d.toBits ++ v) = d.toBits := by
  simp [front,Parse.toBits,scan_args,scan_empty]

@[simp] theorem rest_data (d : Data) (v : Word) : rest (d.toBits ++ v) = v := by
  simp [rest,Parse.toBits,scan_args,scan_empty]

private abbrev State := Word × Word × Word
private def pack (z : State) := pairWords z.1 (pairWords z.2.1 z.2.2)
private def tick (z : State) :=
  let w := z.1
  let d := z.2.1
  let v := z.2.2
  let stop := true :: pairWords w v
  if v = [] then stop
  else if d.headD false then
    false :: pack (w ++ [v.headD false],if v.headD false then d.tail else true::d,v.tail)
  else stop

private theorem tick_space : Space pack tick := by
  have src : Space pack (fun z => pairWords z.1 (pairWords z.2.1 z.2.2)) := Space.id _
  have w := src.fstField
  have d := src.sndField.fstField
  have v := src.sndField.sndField
  have yes : Space pack (fun _ => [true]) := Space.poly (const_poly _)
  have no : Space pack (fun _ => [false]) := Space.poly (const_poly _)
  have tail := v.map (tail_poly polyTime_id)
  have bit := v.map (head_poly polyTime_id)
  have dep := bit.cond (d.map (tail_poly polyTime_id)) (yes.cat d)
  have stop := yes.cat (w.pair v)
  apply ((equal v (Space.poly (const_poly []))).cond stop ((d.map (head_poly polyTime_id)).cond
    (no.cat ((w.cat bit).pair (dep.pair tail))) stop)).change
  intro z
  simp only [decide_eq_true_eq]
  rfl

private theorem run (v w d : Word) (n : ℕ)
    (le : 2*w.length + 2*d.length + 4*v.length + 2 ≤ n) :
    Orbit pack tick n (w,d,v) (pairWords (w ++ (scan d v).1) (scan d v).2) := by
  have live : (pack (w,d,v)).length ≤ n := by
    simp only [pack,pairWords_length]
    omega
  induction v generalizing w d with
  | nil => exact .done live (by simp [tick,scan])
  | cons b v ih =>
    by_cases hd : d.headD false
    · let dep := if b then d.tail else true::d
      have next : 2*(w ++ [b]).length + 2*dep.length + 4*v.length + 2 ≤ n := by
        simp only [List.length_cons,List.length_nil,List.length_append,dep] at le ⊢
        split <;> simp only [List.length_cons,List.length_tail] <;> omega
      have bd : (pack (w ++ [b],dep,v)).length ≤ n := by
        simp only [pack,pairWords_length]
        omega
      refine .next live (z:=(w ++ [b],dep,v)) (by
        simp only [tick,List.cons_ne_nil,↓reduceIte,hd,List.headD_cons,List.tail_cons,dep]
        rfl) ?_
      simpa only [scan,hd,↓reduceIte,dep,List.append_assoc,List.cons_append,List.nil_append] using ih (w ++ [b]) dep next bd
    · exact .done live (by simp only [tick,scan,hd,List.cons_ne_nil,Bool.false_eq_true,↓reduceIte,List.append_nil])

private theorem process : Space id (fun v : Word =>
    pairWords (scan [true] v.tail).1 (scan [true] v.tail).2) := by
  have start : Space id (fun v : Word => pack ([],[true],v.tail)) :=
    (Space.poly (const_poly [])).pair ((Space.poly (const_poly [true])).pair
      (Space.poly (tail_poly polyTime_id)))
  apply repeat_space_boot tick_space (fun v => ([],[true],v.tail)) _ start
    (((PolynomialBound.constant 4).mul PolynomialBound.identity).add (PolynomialBound.constant 4))
  intro v
  simpa using run v.tail [] [true] (4*v.length+4) (by simp; omega)

theorem front_space : Space id front :=
  (Space.poly (take_poly polyTime_id (const_poly [true]))).cat process.fstField

theorem rest_space : Space id rest := process.sndField

#print axioms front_space
#print axioms rest_space
end Bridge.Workspace.ETRParse
