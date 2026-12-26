import SolverStack
import SolverFold

namespace Bridge.Workspace.Branch
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Controller (value)
open Emit (ones)

variable {X : Type} (s : X → Word) (base : X → ℕ) (left right : X → X)
    (combine : X → ℕ → ℕ → ℕ)

def eval : ℕ → X → ℕ
  | 0, x => base x
  | n+1, x => combine x (eval n (left x)) (eval n (right x))

variable (hbase : Short s base) (hl : Space s (s ∘ left)) (hr : Space s (s ∘ right))
    (hc : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {a b : Y → ℕ},
      Space u (fun y => s (x y)) → Short u a → Short u b →
      Short u (fun y => combine (x y) (a y) (b y)))

include hbase hl hr hc

theorem spaceWith (cap : X → ℕ) (hcap : Short s cap)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y)))
    (P : Y → ℕ → X → Prop) (root : ∀ y, P y (depth y) (x y))
    (bl : ∀ y n z, P y (n+1) z → P y n (left z))
    (br : ∀ y n z, P y (n+1) z → P y n (right z))
    {B : ℕ → ℕ} (p : PolynomialBound B)
    (len : ∀ y n z, P y n z → (s z).length ≤ B (u y).length)
    (be : ∀ y n z, P y n z → eval base left right combine n z ≤ cap z) :
    Short u (fun y => eval base left right combine (depth y) (x y)) := by
  obtain ⟨w,hw,e⟩ := hcap
  have width : Space s (fun z => ones (w z).length) := hw.map (repeat_poly true polyTime_id)
  let leaf (z : X) := counter (w z).length (base z)
  let join (z : X) (a b : Word) := counter (w z).length (combine z (value a) (value b))
  let ctx (t : X × Word × Word) := pairWords (s t.1) (pairWords t.2.1 t.2.2)
  have hj : Space ctx (fun t => join t.1 t.2.1 t.2.2) := by
    have h : Space ctx (fun t => s t.1) :=
      (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
    have args : Space ctx (fun t => pairWords t.2.1 t.2.2) :=
      (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
    have a : Space ctx (fun t => t.2.1) :=
      (args.map firstWord_polyTime).change fun _ => firstWord_pair _ _
    have b : Space ctx (fun t => t.2.2) :=
      (args.map secondWord_polyTime).change fun _ => secondWord_pair _ _
    exact (hc Prod.fst h (Short.ofWord a) (Short.ofWord b)).field (width.lift Prod.fst h)
  have exactVal (y : Y) (n : ℕ) (z : X) (h : P y n z) :
      Stack.eval leaf left right join n z = counter (w z).length (eval base left right combine n z) := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      have fit (a : X) (ha : P y n a) : eval base left right combine n a < 2^(w a).length :=
        (be _ _ _ ha).trans_lt ((e a) ▸ counter_bound (w a))
      have l := bl y n z h
      have r := br y n z h
      rw [Stack.eval,ih _ l,ih _ r,eval]
      unfold join
      rw [counter_value (fit _ l),counter_value (fit _ r)]
  obtain ⟨c,k,bound⟩ := hw.length
  have size := p.add ((PolynomialBound.power c k).comp p)
  have live := Stack.spaceWith s leaf left right join (hbase.field width) hl hr hj x depth hx hd
    P root bl br size (by
      intro y n z h
      have le := len y n z h
      rw [exactVal y n z h,counter_length]
      exact ⟨le.trans (Nat.le_add_right _ _),
        ((bound z).trans (powerBound_mono c k le)).trans (Nat.le_add_left _ _)⟩)
  refine ⟨_,live,fun y => ?_⟩
  rw [exactVal _ _ _ (root y)]
  exact counter_value ((be _ _ _ (root y)).trans_lt ((e _) ▸ counter_bound _))

theorem space (bl : ∀ x, (s (left x)).length ≤ (s x).length)
    (br : ∀ x, (s (right x)).length ≤ (s x).length)
    (cap : X → ℕ) (hcap : Short s cap)
    (be : ∀ n z, eval base left right combine n z ≤ cap z)
    {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => s (x y))) (hd : Space u (fun y => ones (depth y))) :
    Short u (fun y => eval base left right combine (depth y) (x y)) := by
  obtain ⟨c,k,bound⟩ := hx.length
  exact spaceWith s base left right combine hbase hl hr hc cap hcap x depth hx hd
    (fun y _ z => (s z).length ≤ (s (x y)).length) (fun _ => le_rfl)
    (fun _ _ z h => (bl z).trans h) (fun _ _ z h => (br z).trans h)
    (PolynomialBound.power c k) (fun y _ _ h => h.trans (bound y)) (fun _ n z _ => be n z)

#print axioms spaceWith
#print axioms space
end Bridge.Workspace.Branch
