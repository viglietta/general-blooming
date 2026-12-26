import SolverAddressTrace

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word}

theorem Space.orDecide {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (a : Space s (fun x => [decide (p x)])) (b : Space s (fun x => [decide (q x)])) :
    Space s (fun x => [decide (p x ∨ q x)]) := by
  apply (a.notDecide.andDecide b.notDecide).notDecide.change
  intro x
  by_cases e : p x <;> by_cases f : q x <;> simp [e,f]

private theorem bit_equiv {P Q : Prop} {dp : Decidable P} {dq : Decidable Q} (h : P ↔ Q) :
    @decide P dp = @decide Q dq := by
  cases propext h
  rw [Subsingleton.elim dp dq]

theorem Space.boolExists {p : X → Bool → Prop}
    (h : ∀ b, Space s (fun x => [decide (p x b)])) :
    Space s (fun x => [@decide (∃ b, p x b) (Classical.propDecidable _)]) := by
  apply ((h false).orDecide (h true)).change
  intro x
  simp only [List.cons.injEq,and_true]
  apply bit_equiv
  constructor
  · rintro (l|r)
    · exact ⟨false,l⟩
    · exact ⟨true,r⟩
  · rintro ⟨b,hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

namespace Param.Address
variable {r : X → Query} {d : ∀ x, SweepData (r x)}

def sliceSet (r : Query) (a : ℝ) := fiber (surface r) (altitude r) a

def CutTest (s : X → Word) (r : X → Query) : Prop :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X) {a : Y → ℝ}
    (z w : ∀ y, Fin (r (x y)).n → ℝ),
    Space t (fun y => s (x y)) → LevelCode t a → VectorRead t z → VectorRead t w →
    (∀ y, z y ∈ sliceSet (r (x y)) (a y)) → (∀ y, w y ∈ sliceSet (r (x y)) (a y)) →
      Space t (fun y => [decide (w y ∈ connectedComponentIn (sliceSet (r (x y)) (a y)) (z y))])

theorem CutTest.lift (h : CutTest s r) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : CutTest u (r ∘ x) := by
  intro Z t y a z w e
  exact h (x ∘ y) z w (ctx.lift y e)

variable {A B : ∀ x, Arc (r x)}

def Link {r : Query} (A B : Arc r) (i j : Bool) :=
  A.edge i = B.edge j ∧ B.port j ∈ connectedComponentIn (sliceSet r (A.edge i)) (A.port i)

theorem link_space (test : CutTest s r) {i j : Bool}
    (left : EndRead s (r:=r) A i) (right : EndRead s (r:=r) B j) :
    Space s (fun x => [decide (Link (r:=r x) (A x) (B x) i j)]) := by
  obtain ⟨L⟩ := left.height
  obtain ⟨R⟩ := right.height
  let p x := (A x).edge i = (B x).edge j
  let sub := @Subtype.val X p
  have ctx := (Space.id s).pull sub
  have same (y : Subtype p) : (B y.val).port j ∈
      sliceSet (r y.val) ((A y.val).edge i) := by
    rw [show (A y.val).edge i = (B y.val).edge j from y.property]
    exact (B y.val).port_mem j
  have result := test sub (fun y => (A y.val).port i) (fun y => (B y.val).port j)
    ctx (L.lift sub ctx) (fun y k e hk => left.vector (sub ∘ y) k (ctx.lift y e) hk)
    (fun y k e hk => right.vector (sub ∘ y) k (ctx.lift y e) hk) (fun y => (A y.val).port_mem i) same
  apply (Space.whenTrue (p:=p) (L.eq R) result).change
  intro x
  by_cases h : (A x).edge i = (B x).edge j
  · rw [dite_eq_left (show p x from h)]
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Link]
    exact (and_iff_right h).symm
  · simp [p,Link,h]

theorem meet_space (test : CutTest s r)
    (left : ∀ i, EndRead s (r:=r) A i) (right : ∀ j, EndRead s (r:=r) B j) :
    Space s (fun x => [decide (Track.Meet (A x) (B x))]) := by
  have result := Space.boolExists (p:=fun x i =>
    ∃ j, Link (r:=r x) (A x) (B x) i j) (fun i =>
      Space.boolExists (p:=fun x j => Link (r:=r x) (A x) (B x) i j)
        (fun j => link_space test (left i) (right j)))
  apply result.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply bit_equiv
  exact Iff.rfl

#print axioms meet_space
end Param.Address
end
end Bridge.Workspace
