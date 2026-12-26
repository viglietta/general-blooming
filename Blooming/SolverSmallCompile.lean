import SolverSmallTest

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open LeanCanny.ETR FiniteDrawing.FiniteZero.Boundary
variable {k n : ℕ}

def packed (z : Fin k → ℝ) (x : ℝ) : Option (Fin k) → ℝ
  | none => x
  | some i => z i

def slot (k : ℕ) : Option (Fin k) → Fin (1+k)
  | none => ⟨0,by omega⟩
  | some i => ⟨i.val+1,by omega⟩

theorem unpack (z : Fin k → ℝ) (x : ℝ) :
    join (1+k) z (line x) ∘ slot k = packed z x := by
  funext i
  cases i with
  | none => simp [join,slot,line,packed]
  | some i => simp [join,slot,packed,Formula.extend]

abbrev Data (k n : ℕ) := (Fin (1+k) → ℝ) × ℝ × (Fin n → ℝ) × ℝ

def env (x : Data k n) := Syntax.env x.1 x.2.1 x.2.2.1 x.2.2.2

def all {J : Type} (e : J ≃ Fin n) (x : Data k n) :
    Option (Fin k) ⊕ J → ℝ := Sum.elim (x.1 ∘ slot k) (x.2.2.1 ∘ e)

theorem vars {J : Type} (e : J ≃ Fin n) (i : Option (Fin k) ⊕ J) :
    Expr env (fun x : Data k n => all e x i) := by
  cases i with
  | inl j => exact (Expr.entry (@env k n) (slot k j).val).equal (fun x => Syntax.env_low _ _ _ _ _)
  | inr j => exact (Expr.entry (@env k n) (Syntax.slot (1+k) (e j).val)).equal (fun x => Syntax.env_space _ _ _ _ _)

theorem compile {Q : (Option (Fin k) → ℝ) → Prop} (q : Test Q) :
    Nonempty (Scheme (fun z x => Q (packed z x))) := by
  obtain ⟨J,fin,f,g,h⟩ := q
  let := Fintype.ofFinite J
  let n := Fintype.card J
  let e : J ≃ Fin n := Fintype.equivFin J
  obtain ⟨p,v⟩ := g.sq.run (g:=all (k:=k) e) (E:=env) (vars e)
  let F := fun (y : Fin (1+k) → ℝ) (w : Fin n → ℝ) =>
    f (Sum.elim (y ∘ slot k) (w ∘ e)) ^ 2
  refine ⟨⟨n,p,F,fun y t w a => v (y,t,w,a),fun _ _ => sq_nonneg _,?_⟩⟩
  intro z x
  rw [h]
  simp only [F,unpack,sq_eq_zero_iff]
  constructor
  · rintro ⟨w,a⟩
    refine ⟨w ∘ e.symm,?_⟩
    have r : w ∘ e.symm ∘ e = w := by funext j; simp
    rw [Function.comp_assoc,r]
    exact a
  rintro ⟨w,a⟩
  exact ⟨w ∘ e,a⟩

#print axioms compile
end TriangleTree.SmallTest
