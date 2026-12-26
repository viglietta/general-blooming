import SolverPortChoice

namespace Bridge.Workspace.PortChoice
open Complexity FiniteDrawing.FiniteZero Thom
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {v b y : X → ℝ} {p : X → Poly} {d : X → ℕ}

theorem refineList (p : X → Poly) (d : X → ℕ) (P : RootList s p d) :
    RootList s (fun x => BandSample.refinePoly (p x)) (fun x => 2*d x-1) :=
  ⟨BandSample.access P.coeff P.degree P.bound,
    ((Short.const s 2).mul P.degree).sub (Short.const s 1),
    fun x => BandSample.nonzero (P.nz x),fun x => BandSample.degree (P.bound x)⟩

private theorem decEq {P Q : Prop} [Decidable P] (e : P ↔ Q) :
    decide P = @decide Q (Classical.propDecidable Q) := by simp [e]

theorem sameSide (V : LevelCode s v) (Y : LevelCode s y) (B : LevelCode s b) :
    Space s (fun x => [decide ((v x < b x) ↔ (y x < b x))]) := by
  apply ((Short.of_bit (V.lt B)).eq_bit (Short.of_bit (Y.lt B))).change
  intro x
  by_cases h : v x < b x <;> by_cases k : y x < b x <;> simp [h,k]

theorem verify (P : RootList s p d) (V : LevelCode s v) (Y : LevelCode s y) :
    Space s (fun x => [decide (agrees (p x) (v x) (y x))]) := by
  have check : RootTest s (fun x => BandSample.refinePoly (p x)) (fun x b =>
      (p x).eval b ≠ 0 ∧ ¬((v x < b) ↔ (y x < b))) := by
    intro Z u x b ctx B _
    have test := sameSide (V.lift x ctx) (Y.lift x ctx) B
    apply ((NearCut.has (P.lift x ctx) B).notDecide.andDecide test.notDecide).change
    intro z
    simp only [List.cons.injEq,and_true]
    apply decEq
    rfl
  apply ((refineList p d P).search (f:=fun x b => (p x).eval b ≠ 0 ∧ ¬((v x < b) ↔ (y x < b))) check).notDecide.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply decEq
  rfl

theorem select (P : RootList s p d) (V : LevelCode s v)
    (root : ∀ x, (p x).eval (y x) = 0)
    (id : ∀ x w, (p x).eval w = 0 → (agrees (p x) (v x) w ↔ y x = w)) :
    Nonempty (LevelCode s y) := by
  have check : RootTest s p (fun x w => agrees (p x) (v x) w) := by
    intro Z u x b ctx B _
    exact verify (P.lift x ctx) (V.lift x ctx) B
  obtain ⟨w,code,h⟩ := P.pick check (fun x => ⟨y x,root x,(id x _ (root x)).mpr rfl⟩)
  have eq : y = w := funext fun x => (id x _ (h x).1).mp (h x).2
  rwa [eq]

#print axioms verify
#print axioms select
end
end Bridge.Workspace.PortChoice
