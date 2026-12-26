import SolverReach
import SolverCounter

namespace Bridge.Succinct
open Complexity GateInit ConvexUnfolding SectionE.RegisteredPairMaps
open Workspace (Space)
open Emit (ones)
open SourceSpace (Bits)

def resize (n : ℕ) (w : Word) : Bits n :=
  ⟨Controller.field n (Controller.value w),Controller.length_field n _⟩

theorem resize_ok {n : ℕ} (w : Bits n) : resize n w.val = w := by
  apply Subtype.ext
  have e := Workspace.counter_roundtrip w.val
  rw [w.property] at e
  exact e.symm

variable {X : Type} {s : X → Word}
theorem resize_space {u : X → Word} {n : X → ℕ}
    (a : Space s (fun x => ones (n x))) (b : Space s u) :
    Space s (fun x => (resize (n x) (u x)).val) := by
  apply ((a.pair b).map (field_poly firstWord_polyTime secondWord_polyTime)).change
  intro x
  rw [firstWord_pair,secondWord_pair,Emit.ones_length,← GateInit.conv]
  rfl

def extend (s : X → Word) (p : X × Word) := pairWords (s p.1) p.2

theorem fst_space {f : X → Word} (h : Space s f) :
    Space (extend s) (fun y => f y.1) :=
  h.lift Prod.fst ((Space.poly firstWord_polyTime).change (fun _ => firstWord_pair _ _))
theorem snd_space (s : X → Word) : Space (extend s) (fun y => y.2) :=
  (Space.poly secondWord_polyTime).change (fun _ => secondWord_pair _ _)

theorem and_space {p q : X → Bool} (a : Space s (fun x => [p x])) (b : Space s (fun x => [q x])) :
    Space s (fun x => [p x && q x]) := by
  apply ((a.pair b).map (bool_poly (· && ·) firstWord_polyTime secondWord_polyTime)).change
  intro x
  rw [firstWord_pair,secondWord_pair]
  rfl

structure Labels (X : Type) where
  width : X → ℕ
  context : X → Word
  edge : Edge
  accept : Bool → X → Word → Bool

namespace Labels
variable (L : Labels X)
structure Effective (s : X → Word) : Prop where
  width : Space s (fun x => ones (L.width x))
  context : Space s L.context
  edge : Admissible L.edge
  accept : ∀ t, Space (extend s) (fun y => [L.accept t y.1 y.2])

def atPair (x : X) (a b : Word) :=
  L.accept false x a && L.accept true x b &&
    answer L.edge (L.context x) (resize (L.width x) a) (resize (L.width x) b)

theorem pair_space (h : L.Effective s) :
    Space (extend (extend s)) (fun z => [L.atPair z.1.1 z.1.2 z.2]) := by
  have left := fst_space (h.accept false)
  have right : Space (extend (extend s)) (fun z => [L.accept true z.1.1 z.2]) :=
    (h.accept true).lift (fun z : (X × Word) × Word => (z.1.1,z.2))
      ((fst_space (fst_space (Space.id s))).pair (snd_space _))
  have len := fst_space (fst_space h.width)
  have a := resize_space len (fst_space (snd_space s))
  have b := resize_space len (snd_space (extend s))
  exact and_space (and_space left right)
    (search_space L.edge h.edge _ _ (fst_space (fst_space h.context)) a b)

def Connected (x : X) :=
  ∃ a b : Bits (L.width x), L.accept false x a.val = true ∧ L.accept true x b.val = true ∧
    SingleCut.Reach (fun i j : Bits (L.width x) => L.edge (L.context x) i.val j.val = true) a b

theorem connected_iff (x : X) : L.Connected x ↔
    ∃ a : Word, a.length = L.width x ∧ ∃ b : Word, b.length = L.width x ∧ L.atPair x a b = true := by
  constructor
  · rintro ⟨a,b,h,k,u⟩
    exact ⟨a.val,a.property,b.val,b.property,by
      rw [atPair,h,k,resize_ok,resize_ok,(answer_ok _ _ _ _).mpr u]; rfl⟩
  · rintro ⟨a,ha,b,hb,u⟩
    let i : Bits (L.width x) := ⟨a,ha⟩
    let j : Bits (L.width x) := ⟨b,hb⟩
    change L.atPair x i.val j.val = true at u
    rw [atPair,resize_ok,resize_ok,Bool.and_eq_true,Bool.and_eq_true,answer_ok] at u
    exact ⟨i,j,u.1.1,u.1.2,u.2⟩

#print axioms pair_space
#print axioms connected_iff
end Labels
end Bridge.Succinct
