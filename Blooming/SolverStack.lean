import SolverStackRun

namespace Bridge.Workspace.Stack
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones ones_length)

variable {X : Type} (s base : X → Word) (left right : X → X)
    (combine : X → Word → Word → Word)
    (hbase : Space s base) (hl : Space s (s ∘ left)) (hr : Space s (s ∘ right))
    (hc : Space (fun z : X × Word × Word => pairWords (s z.1) (pairWords z.2.1 z.2.2))
      (fun z => combine z.1 z.2.1 z.2.2))

include hbase hl hr hc

theorem spaceWith {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y)))
    (P : Y → ℕ → X → Prop) (root : ∀ y, P y (depth y) (x y))
    (bl : ∀ y n z, P y (n+1) z → P y n (left z))
    (br : ∀ y n z, P y (n+1) z → P y n (right z))
    {B : ℕ → ℕ} (p : PolynomialBound B)
    (len : ∀ y n z, P y n z → (s z).length ≤ B (u y).length ∧
      (eval base left right combine n z).length ≤ B (u y).length) :
    Space u (fun y => eval base left right combine (depth y) (x y)) := by
  obtain ⟨c,k,d⟩ := hd.length
  have e := PolynomialBound.power c k
  have frameSize : PolynomialBound (fun m => cost (B m) (powerBound c k m)) :=
    (((PolynomialBound.constant 6).mul p).add
      ((PolynomialBound.constant 2).mul e)).add (PolynomialBound.constant 6)
  have bound := (e.add (PolynomialBound.constant 1)).mul frameSize
  have start := enter_space s (x:=x) hx hd (Space.poly (const_poly []))
  refine repeat_space_boot (step_space s base left right combine hbase hl hr hc)
    (fun y => enter (x y) (ones (depth y)) []) _ start bound ?_
  intro y
  have le : depth y ≤ powerBound c k (u y).length := (ones_length _).symm.le.trans (d y)
  refine run s base left right combine (B:=B (u y).length) (N:=powerBound c k (u y).length)
    (P y) (bl y) (br y) (len y) _ _ _ _ (root y) le ?_ (.inl rfl)
  rw [List.length_nil,Nat.zero_add]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

variable (bl : ∀ x, (s (left x)).length ≤ (s x).length)
    (br : ∀ x, (s (right x)).length ≤ (s x).length)
include bl br

theorem spacePoly {p : ℕ → ℕ} (poly : PolynomialBound p)
    (be : ∀ n x, (eval base left right combine n x).length ≤ p ((s x).length+n))
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y))) :
    Space u (fun y => eval base left right combine (depth y) (x y)) := by
  obtain ⟨a,b,source⟩ := hx.length
  obtain ⟨c,d,height⟩ := hd.length
  obtain ⟨e,f,pb⟩ := poly
  have input := PolynomialBound.power a b
  have output := (PolynomialBound.power e f).comp (input.add (PolynomialBound.power c d))
  apply spaceWith s base left right combine hbase hl hr hc x depth hx hd
    (fun y n z => (s z).length ≤ (s (x y)).length ∧ n ≤ depth y)
    (fun _ => ⟨le_rfl,le_rfl⟩)
    (fun _ _ z h => ⟨(bl z).trans h.1,Nat.le_of_succ_le h.2⟩)
    (fun _ _ z h => ⟨(br z).trans h.1,Nat.le_of_succ_le h.2⟩)
    (input.add output)
  intro y n z h
  have ls := h.1.trans (source y)
  have ld := h.2.trans ((ones_length _).symm.le.trans (height y))
  have le := powerBound_mono e f (Nat.add_le_add ls ld)
  exact ⟨ls.trans (Nat.le_add_right _ _), ((be n z).trans ((pb _).trans le)).trans
    (Nat.le_add_left _ _)⟩

theorem space (be : ∀ n x, (eval base left right combine n x).length ≤ (s x).length)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y))) :
    Space u (fun y => eval base left right combine (depth y) (x y)) :=
  spacePoly s base left right combine hbase hl hr hc bl br PolynomialBound.identity
    (fun n z => (be n z).trans (Nat.le_add_right _ _)) x depth hx hd

#print axioms spaceWith
#print axioms spacePoly
#print axioms space
end Bridge.Workspace.Stack
