import SourceLift
import SingleCut.Main
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace FreeNet.Source
open SingleCut.Marked

section Normalization
variable {E J : Type} (G : Network E J) (goal : E → Bool)

def orient (x : E → Bool) (i : E) : Bool := if goal i then x i else !(x i)

theorem orient_involutive (x : E → Bool) : orient goal (orient goal x) = x := by
  ext i
  cases h : goal i <;> simp [orient,h]

theorem orient_end : orient goal goal = fun _ => true := by
  ext i
  cases h : goal i <;> simp [orient,h]

theorem orient_eq (x y : E → Bool) (i : E) :
    orient goal x i = orient goal y i ↔ x i = y i := by
  cases h : goal i <;> simp [orient,h]

def directed : Network E J where
  gate := G.gate
  pos j := orient goal (G.pos j)

theorem inward (x : E → Bool) (j : J) :
    (directed G goal).inward (orient goal x) j = G.inward x j := by
  funext i
  exact propext (orient_eq goal x _ i)

theorem directed_legal (x : E → Bool) :
    (directed G goal).legal (orient goal x) ↔ G.legal x := by
  unfold Network.legal
  simp only [inward]
  rfl

theorem directed_protected (hp : G.protectedOR) : (directed G goal).protectedOR := by
  intro x hx j
  have h := (directed_legal G goal (orient goal x)).mp (by rwa [orient_involutive])
  have e := inward G goal (orient goal x) j
  rw [orient_involutive] at e
  rw [e]
  exact hp _ h j

theorem directed_step {x y : E → Bool} (h : SingleCut.Flip G.legal x y) :
    Path (directed G goal).legal (orient goal x) (orient goal y) := by
  obtain ⟨hx,hy,i,ne,eq⟩ := h
  exact .single ⟨(directed_legal G goal _).mpr hx,(directed_legal G goal _).mpr hy,
    i,mt (orient_eq goal x y i).mp ne,fun j h => (orient_eq goal x y j).mpr (eq j h)⟩

theorem directed_path (x y : E → Bool) :
    Path (directed G goal).legal (orient goal x) (orient goal y) ↔ Path G.legal x y := by
  refine ⟨?_,SingleCut.Reach.lift _ (fun e => directed_step G goal e)⟩
  intro h
  have e := SingleCut.Reach.lift _ (fun e => directed_step (directed G goal) goal e) h
  have eq : directed (directed G goal) goal = G := by
    unfold directed
    simp only [orient_involutive]
  rwa [eq,orient_involutive,orient_involutive] at e

theorem path_iff {P : (E → Bool) → Prop} (x y : E → Bool) :
    Relation.ReflTransGen (Flip P) x y ↔ Path P x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact ih.trans (.single e)
  · intro h
    induction h with
    | refl => exact .refl
    | step e _ ih => exact Relation.ReflTransGen.head e ih
end Normalization

section Clauses
variable {E : Type}

def triple (fallback : Lit E) : Clause E → Row E
  | [] => fun _ => fallback
  | [u] => fun _ => u
  | [u,v] => fun i => match i with | .a => u | _ => v
  | u::v::w::_ => fun i => match i with | .a => u | .b => v | .c => w

theorem triple_cases {P : Tag → Prop} : (∃ i, P i) ↔ P .a ∨ P .b ∨ P .c := by
  constructor
  · rintro ⟨i,h⟩
    cases i <;> tauto
  · rintro (h|h|h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

theorem triple_iff (fallback : Lit E) (C : Clause E)
    (hp : 0 < C.length) (hw : C.length ≤ 3) (x : E → Bool) :
    (∃ i, x (triple fallback C i).1 = (triple fallback C i).2) ↔
      ∃ l ∈ C, x l.1 = l.2 := by
  rw [triple_cases]
  match C with
  | [] => contradiction
  | [u] | [u,_] | [u,_,_] => simp [triple]
  | _::_::_::_::_ => simp at hw; omega

def rows (fallback : Lit E) (F : CNF E) (j : Fin F.length) : Row E :=
  triple fallback (F.get j)

theorem rows_iff (fallback : Lit E) (F : CNF E)
    (hp : ∀ C ∈ F, 0 < C.length) (hw : ∀ C ∈ F, C.length ≤ 3) :
    satisfies (rows fallback F) = models F := by
  ext x
  unfold satisfies models rows
  constructor
  · intro h C hC
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    exact (triple_iff fallback _ (hp _ (List.get_mem F i)) (hw _ (List.get_mem F i)) x).mp (h i)
  · intro h i
    exact (triple_iff fallback _ (hp _ (List.get_mem F i)) (hw _ (List.get_mem F i)) x).mpr
      (h _ (List.get_mem F i))
end Clauses

namespace Marked
variable {n : ℕ} (I : SingleCut.Instance n)

abbrev Clauses := Fin I.problem.cnf.length
abbrev Edges := Bits (Fin n ⊕ Bool) (Clauses I)
abbrev Gates := Clauses I × Test

def selector : Gates I := ⟨⟨0,by
  unfold SingleCut.Instance.problem SingleCut.Marked.gate
  simp⟩,.fixed⟩

theorem edges_card :
    Fintype.card (Edges I) = n + 2 + I.problem.cnf.length * 6 := by
  have h : Fintype.card Port = 6 := by decide
  simp [Edges,Bits,Clauses,h]

theorem gates_card : Fintype.card (Gates I) = I.problem.cnf.length * 10 := by
  have h : Fintype.card Test = 10 := by decide
  simp [Gates,Clauses,h]

theorem count :
    Fintype.card (Edges I) + Fintype.card (Gates I) ≤ n + 32*I.nodes.length + 34 := by
  have h : I.problem.cnf.length ≤ 2 * I.nodes.length + 2 := clause_bound I.nodes _
  rw [edges_card,gates_card]
  omega

def table : Clauses I → Row (Fin n ⊕ Bool) :=
  rows (.inr false,false) I.problem.cnf

def net : Network (Edges I) (Gates I) :=
  directed (machine (table I)) (encode (table I) I.final)

def start : Edges I → Bool :=
  orient (encode (table I) I.final) (encode (table I) I.initial)

theorem row_spec : satisfies (table I) = models I.problem.cnf :=
  rows_iff _ _ I.problem.nonempty (width_bound _ _)

theorem gates (j : Gates I) : ((net I).gate j).simple := simple _ _

theorem protected_or_net : (net I).protectedOR :=
  directed_protected _ _ (protected_or _)

theorem initial : (net I).legal (start I) :=
  (directed_legal _ _ _).mpr (encode_ok _ (by rw [row_spec]; exact I.legalInitial))

theorem final : (net I).legal (fun _ => true) := by
  rw [← orient_end (encode (table I) I.final)]
  exact (directed_legal _ _ _).mpr (encode_ok _ (by rw [row_spec]; exact I.legalFinal))

theorem reach_iff :
    Relation.ReflTransGen (Flip (net I).legal) (start I) (fun _ => true) ↔ I.canReverse := by
  rw [path_iff,← orient_end (encode (table I) I.final)]
  unfold net start
  rw [directed_path,iff_path,row_spec]
  exact ncl_iff I.nodes I.marked I.start I.legal

end Marked
end FreeNet.Source

#print axioms FreeNet.Source.Marked.reach_iff
#print axioms FreeNet.Source.Marked.protected_or_net
#print axioms FreeNet.Source.Marked.count
