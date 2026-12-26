import CoordPointTest
import CoordOccurrencesPath
import CoordSeparationLift

noncomputable section
namespace FiniteDrawing.Occurrence
open SaddleShell

variable (x : Binary.File)

def contact (a b y : State x) :=
  ∀ d e, ∀ P, inside x a d P → ∀ Q, inside x a e Q →
    ∀ X Y, image x a y d P X → image x a y e Q Y →
    ∀ Z W, image x a b d P Z → image x a b e Q W → (X = Y ↔ Z = W)

theorem contact_iff (y : State x) :
    contact x (start x) (finish x) y ↔ Exact x y := by
  simp only [contact,inside_iff,image,Exact,Lift]

def test (r : ContactPolicy) (strict : Bool) (a b y : State x) : Prop :=
  if strict then y = a ∨ (admissible x a b y r ∧ contact x a b y)
  else admissible x a b y r

def records (r : ContactPolicy) (strict : Bool) :=
  {p : Storage x × State x | gates x p.1 ∧
    test x r strict (readPoint x p.1 false) (readPoint x p.1 true) p.2}

def endpoint (t : Bool) :=
  {p : Storage x × State x | gates x p.1 ∧ p.2 = readPoint x p.1 t}

theorem endpoint_eq (t : Bool) :
    endpoint x t = {(constants x, if t then finish x else start x)} := by
  ext ⟨z,y⟩
  simp only [endpoint,Set.mem_ofPred_eq,forced,Set.mem_singleton_iff,Prod.mk.injEq]
  apply and_congr_right
  rintro rfl
  cases t <;> simp only [read_start,read_finish,Bool.false_eq_true,ite_false,ite_true]

theorem records_eq (r : ContactPolicy) (s : Bool) :
    records x r s = {p : Storage x × State x | p.1 = constants x ∧
      p.2 ∈ (if s then insert (start x) (strictFree x r) else free x r)} := by
  ext ⟨z,y⟩
  simp only [records,Set.mem_ofPred_eq,forced]
  apply and_congr_right
  rintro rfl
  cases s <;> simp [test,read_start,read_finish,admissible_iff,contact_iff,free,strictFree]

theorem pinned {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (z : A) (S : Set B) (a b : B) :
    JoinedIn {p : A × B | p.1 = z ∧ p.2 ∈ S} (z,a) (z,b) ↔ JoinedIn S a b := by
  constructor
  · intro p
    apply (p.map continuous_snd.continuousOn).mono
    rintro _ ⟨u,hu,rfl⟩
    exact hu.2
  · intro p
    have c : Continuous (fun y : B => (z,y)) := continuous_const.prodMk continuous_id
    apply (p.map c.continuousOn).mono
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨rfl,hu⟩

variable [TopologicalSpace (Storage x)]

def query (r : ContactPolicy) (strict : Bool) :=
  ∃ p ∈ endpoint x false, ∃ q ∈ endpoint x true, JoinedIn (records x r strict) p q

theorem query_iff (r : ContactPolicy) (s : Bool) :
    query x r s ↔ if s then (∃ M : Motion (Binary.data x) r, M.Strict)
      else Binary.language r (Binary.code x) := by
  simp only [query,endpoint_eq,Set.mem_singleton_iff,exists_eq_left,
    Bool.false_eq_true,ite_false,ite_true,records_eq,pinned]
  cases s
  · exact file_iff x r
  · exact strict_join_iff x r

@[instance_reducible] def boxTopology : (e : FreeNet.Physical.Formula) → TopologicalSpace (Register.Box e)
  | .literal .. => inferInstanceAs (TopologicalSpace ℝ)
  | .node _ l r =>
    letI := boxTopology l
    letI := boxTopology r
    inferInstanceAs (TopologicalSpace (ℝ × Register.Box l × Register.Box r))

@[instance_reducible] def storageTopology (f : Binary.File) : TopologicalSpace (Storage f) :=
  letI (d : Face f) (j : Slot f d) (t : Bool) (k : Axis) :
      TopologicalSpace (Register.Box (expr f d j t k)) := boxTopology _
  inferInstanceAs (TopologicalSpace (∀ d : Face f, ∀ j : Slot f d, ∀ t : Bool,
    ∀ k : Axis, Register.Box (expr f d j t k)))

def onWord (r : ContactPolicy) (s : Bool) (w : Complexity.Word) : Prop :=
  ∃ f, FreeNet.Physical.Drawing.decodeFile w = some f ∧
    @query f (storageTopology f) r s

theorem onWord_iff (r : ContactPolicy) (s : Bool) (w : Complexity.Word) :
    onWord r s w ↔ ∃ f, Binary.code f = w ∧
      ∃ M : Motion (Binary.data f) r, s = true → M.Strict := by
  simp only [onWord,FreeNet.Physical.Drawing.decode_iff,query_iff,Binary.exact_file]
  cases s <;> simp

theorem ordinary_iff (r : ContactPolicy) (w : Complexity.Word) :
    onWord r false w ↔ Binary.language r w := by
  simp [onWord_iff,Binary.language]

#print axioms onWord_iff
#print axioms ordinary_iff
#print axioms endpoint_eq
#print axioms query_iff
end FiniteDrawing.Occurrence
