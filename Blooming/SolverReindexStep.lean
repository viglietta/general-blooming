import SolverTermRead
import SolverResidual

namespace Bridge.Workspace
open Complexity LeanCanny LeanCanny.ETR
open Emit (ones)

def TermMap {X : Type} (s : X → Word) (v : X → ℕ → Term) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Space u (fun y => ones (i y)) →
      Space u (fun y => (v (x y) (i y)).toData.toBits)

def Reindex {X : Type} (s : X → Word) (r : X → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Space u (fun y => ones (i y)) →
      Space u (fun y => ones (r (x y) (i y)))

def replaceVars (v : ℕ → Term) : Term → Term
  | .const a => .const a
  | .var i => v i
  | .add p q => .add (replaceVars v p) (replaceVars v q)
  | .mul p q => .mul (replaceVars v p) (replaceVars v q)

theorem replaceVars_eval {R : Type*} [CommRing R] (v : ℕ → Term) (p : Term) (z : ℕ → R) :
    (replaceVars v p).eval z = p.eval (fun i => (v i).eval z) := by
  induction p <;> simp_all [replaceVars,Term.eval]

theorem replaceVars_rename (r : ℕ → ℕ) (p : Term) :
    replaceVars (fun i => .var (r i)) p = p.rename r := by
  induction p <;> simp_all [replaceVars,Term.rename]

namespace Rename
open ReadTerm
open FiniteDrawing.Compile.Serial (beginNode)
open ConvexUnfolding GateInit

abbrev Stack := List (Option Term)
def data : Option Term → Data
  | some t => t.toData
  | none => Data.empty
def tape (l : Stack) := Parse.args (l.map data)
def item (l : Stack) := l.head?.getD none
def node (l : Stack) := (item l).getD (.const 0)

def push (l : Stack) : Stack :=
  match item l with
  | some (.add p q) | some (.mul p q) => some p :: some q :: none :: l.tail
  | _ => l.tail

def write (v : ℕ → Term) (l : Stack) : Word :=
  match item l with
  | none => [true]
  | some (.var i) => (v i).toData.toBits
  | some (.const a) => (Term.const a).toData.toBits
  | some (.add _ _) => beginNode 2
  | some (.mul _ _) => beginNode 3

theorem first : Space tape (fun l => (data (item l)).toBits) := by
  apply (Parse.first.pull (List.map data)).change
  intro l
  cases l <;> rfl

theorem rest : Space tape (fun l => tape l.tail) := by
  apply (Parse.rest.pull (List.map data)).change
  intro l
  cases l <;> rfl

theorem vacant : Space tape (fun l => [(item l).isNone]) := by
  apply first.dataLength.zero_bit.change
  intro l
  cases item l with
  | none => rfl
  | some a => cases a <;> simp [data,Term.toData,Data.asList]

theorem readable : Space tape (fun l => (node l).toData.toBits) := by
  apply (vacant.cond (Space.poly (const_poly (Term.const 0).toData.toBits)) first).change
  intro l
  unfold node
  cases item l <;> rfl

theorem tape_cons (a : Option Term) (l : Stack) :
    tape (a::l) = (data a).toBits ++ tape l := by rw [tape,List.map_cons,Parse.args_cons]; rfl

theorem push_space : Space tape (fun l => tape (push l)) := by
  have pair := (arg_space readable false).cat ((arg_space readable true).cat
    ((Space.poly (const_poly Data.empty.toBits)).cat rest))
  apply (((tag_space readable).lt_bit (Short.const tape 2)).cond rest pair).change
  intro l
  unfold node push
  cases item l with
  | none => rfl
  | some p =>
    cases p <;> simp [tag,arg,tape_cons,data]

variable {X : Type} {s : X → Word} {v : X → ℕ → Term}

theorem write_space {Y : Type} {u : Y → Word} {x : Y → X} {l : Y → Stack}
    (hv : TermMap s v) (ctx : Space u (fun y => s (x y))) (hl : Space u (fun y => tape (l y))) :
    Space u (fun y => write (v (x y)) (l y)) := by
  have top : Space u (fun y => (node (l y)).toData.toBits) := readable.lift l hl
  have n := tag_space top
  have idx : Space u (fun y => ones (index (node (l y)))) := (top.childData 1).dataUnaryLength
  have atom := (n.eq_bit (Short.const u 0)).cond top (hv x ctx idx)
  have op := (n.eq_bit (Short.const u 2)).cond
    (Space.poly (const_poly (beginNode 2))) (Space.poly (const_poly (beginNode 3)))
  apply ((vacant.lift l hl).cond (Space.poly (const_poly [true]))
    ((n.lt_bit (Short.const u 2)).cond atom op)).change
  intro y
  unfold node write
  cases item (l y) with
  | none => rfl
  | some p => cases p <;> simp [tag]

abbrev State (X : Type) := X × Stack × Word
def code (s : X → Word) (z : State X) :=
  pairWords (s z.1) (pairWords (tape z.2.1) z.2.2)

def tick (s : X → Word) (v : X → ℕ → Term) (z : State X) : Word :=
  if z.2.1.isEmpty then true :: z.2.2
  else false :: code s (z.1,push z.2.1,z.2.2 ++ write (v z.1) z.2.1)

theorem tick_space (hv : TermMap s v) : Space (code s) (tick s v) := by
  have init : Space (code s) (fun z => pairWords (s z.1) (pairWords (tape z.2.1) z.2.2)) :=
    Space.id _
  have file := init.fstField
  have stk := init.sndField.fstField
  have out := init.sndField.sndField
  have test : Space (code s) (fun z => [z.2.1.isEmpty]) := by
    apply (stk.map (Emit.head_poly polyTime_id)).change
    intro z
    cases z.2.1 with
    | nil => rfl
    | cons a l => rw [tape_cons,Parse.toBits]; rfl
  have pushed := push_space.lift (fun z : State X => z.2.1) stk
  have emit := write_space (x:=Prod.fst) (l:=fun z : State X => z.2.1) hv file stk
  exact test.cond ((Space.poly (const_poly [true])).cat out)
    ((Space.poly (const_poly [false])).cat (file.pair (pushed.pair (out.cat emit))))

#print axioms tick_space
end Rename
end Bridge.Workspace
