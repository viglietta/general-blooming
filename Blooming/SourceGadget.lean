import Boxes
import SingleCut.Marked

namespace FreeNet.Source
open SingleCut.Marked

inductive Tag | a | b | c deriving DecidableEq, Fintype
inductive Port | x | z | u | w | c | anchor deriving DecidableEq, Fintype

abbrev Path {α : Type} (legal : (α → Bool) → Prop) :=
  SingleCut.Reach (SingleCut.Flip legal)

theorem reverse {α : Type} {legal : (α → Bool) → Prop} {u v : α → Bool}
    (h : Path legal u v) : Path legal v u := by
  apply h.reverse
  rintro a b ⟨ha,hb,i,he,hd⟩
  exact ⟨hb,ha,i,he.symm,fun j hj => (hd j hj).symm⟩

def Ok (f : Tag → Prop) (q : Port → Bool) :=
  q .anchor = true ∧
  (q .x = true ∨ q .u = true ∨ q .z = true) ∧ ¬(q .x = true ∧ q .z = true) ∧
  (q .w = true ∨ q .u = false ∨ q .c = true) ∧ ¬(q .w = true ∧ q .c = true) ∧
  (q .x = true → f .a) ∧ (q .z = true → f .b) ∧
  (q .w = true → f .a ∧ f .b) ∧ (q .c = true → f .c)

def code (x z u w c : Bool) : Port → Bool
  | .x => x
  | .z => z
  | .u => u
  | .w => w
  | .c => c
  | .anchor => true

def witness : Tag → Port → Bool
  | .a => code true false false false false
  | .b => code false true false false false
  | .c => code false false true false true

variable {f : Tag → Prop} {q : Port → Bool}

theorem sound (h : Ok f q) : ∃ j, f j := by
  by_contra! e
  unfold Ok at h
  grind [cases Bool]

theorem witness_ok {j : Tag} (h : f j) : Ok f (witness j) := by
  cases j <;> simp [Ok,witness,code] <;> exact h

private theorem hop {p q : Port → Bool} (i : Port) (hp : Ok f p) (hq : Ok f q)
    (h : p i ≠ q i) (same : ∀ j, j ≠ i → p j = q j) : Path (Ok f) p q :=
  .single ⟨hp,hq,i,h,same⟩

private def standby (b : Bool) := code false false true b (!b)

private theorem upA (ha : f .a) (b : Bool) (h : if b then f .a ∧ f .b else f .c) :
    Path (Ok f) (witness .a) (standby b) := by
  let p := code true false false b (!b)
  let v := code true false true b (!b)
  have hp : Ok f p := by cases b <;> simp [Ok,p,code] at * <;> grind
  have hv : Ok f v := by cases b <;> simp [Ok,v,code] at * <;> grind
  have he : Ok f (standby b) := by cases b <;> simp [Ok,standby,code] at * <;> grind
  refine (hop (if b then .w else .c) (witness_ok ha) hp ?_ ?_).trans
    ((hop .u hp hv ?_ ?_).trans (hop .x hv he ?_ ?_))
  all_goals cases b <;> decide

private theorem upB (hb : f .b) (b : Bool) (h : if b then f .a ∧ f .b else f .c) :
    Path (Ok f) (witness .b) (standby b) := by
  let p := code false true false b (!b)
  let v := code false true true b (!b)
  have hp : Ok f p := by cases b <;> simp [Ok,p,code] at * <;> grind
  have hv : Ok f v := by cases b <;> simp [Ok,v,code] at * <;> grind
  have he : Ok f (standby b) := by cases b <;> simp [Ok,standby,code] at * <;> grind
  refine (hop (if b then .w else .c) (witness_ok hb) hp ?_ ?_).trans
    ((hop .u hp hv ?_ ?_).trans (hop .z hv he ?_ ?_))
  all_goals cases b <;> decide

theorem exchange {i j : Tag} (hi : f i) (hj : f j) :
    Path (Ok f) (witness i) (witness j) := by
  cases i <;> cases j
  · exact .refl _
  · exact (upA hi true ⟨hi,hj⟩).trans (reverse (upB hj true ⟨hi,hj⟩))
  · exact upA hi false hj
  · exact (upB hi true ⟨hj,hi⟩).trans (reverse (upA hj true ⟨hj,hi⟩))
  · exact .refl _
  · exact upB hi false hj
  · exact reverse (upA hj false hi)
  · exact reverse (upB hj false hi)
  · exact .refl _

end FreeNet.Source
