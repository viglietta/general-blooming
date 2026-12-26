import SolverContactRadiusMerge
import SolverLevelSearch

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom Finset Param
noncomputable section

variable {X : Type} {s : X → Word} {n D d : X → ℕ} {p : X → Poly}

theorem normalize (hn : Short s n) (hD : Short s D) (h : RootList s p d)
    (le : ∀ x, d x ≤ D x + 1) :
    ∃ (A : X → ℤ) (g : ∀ x, Fin (n x) → Polar.Table),
      ExactInt s A ∧ (∀ x, A x ≠ 0) ∧ AxisAccess s g ∧
      ∀ x (i : Fin (n x)) v, (p x).eval v = 0 →
        ((A x : ℝ) * v) ^ (D x+1) =
        ∑ b ∈ range (D x+1), ∑ j ∈ range (0+1),
          (g x i b j : ℝ) * (0:ℝ) ^ j * ((A x : ℝ) * v) ^ b := by
  obtain ⟨c,hc,eq⟩ := h.coeff
  let G (x : X) (_ : Fin (n x)) (b _ : ℕ) := c x b
  have fast : AxisAccess s G := by
    intro Y u x i ctx hi Z t y b j sub hb hj
    exact hc (x ∘ y) (ctx.lift y sub) hb
  have live (x : X) (i : Fin (n x)) : BivarNZ 0 (d x) (G x i) := by
    obtain ⟨b,hb,ne⟩ := coeff_ne (h.nz x) (h.bound x)
    exact ⟨b,hb,0,le_rfl,fun e => ne ((eq x b).symm.trans (by change c x b = 0 at e; simp [e]))⟩
  obtain ⟨_,access,_,read,law⟩ := ScaleFamily.family (G:=G) hn hD (Short.const s 0)
    h.degree (ExactInt.const s 1) fast le (fun _ => by decide) live
  let C x := ScaleFamily.A 0 (d x) 1 (G x)
  obtain ⟨a,ha,ok⟩ := access
  have deg (x : X) : natDegree (C x) ≤ 0 := by simpa [C] using (law x).2.1
  have cast (x : X) : (a x 0 : ℝ) = (C x).eval 0 := by
    rw [eval_value (deg x),ok]
    simp [Thom.value,C]
  refine ⟨fun x => a x 0,fun x => ScaleFamily.rows (D x) 0 (d x) 1 (G x),
    ha id (Space.id s) (Short.const _ 0),?_,read,?_⟩
  · intro x bad
    obtain ⟨j,hj,ne⟩ := coeff_ne (law x).1 (deg x)
    have z : j = 0 := by omega
    change a x 0 = 0 at bad
    rw [z,← ok,bad,Int.cast_zero] at ne
    exact ne rfl
  · intro x i v root
    have eqn : Bivariate 0 (d x) (G x i) 0 v = 0 := by
      rw [eval_value (h.bound x)] at root
      simpa [Bivariate,Extremum.twoValue,Thom.value,G,eq] using root
    rw [cast]
    simpa only [ScaleFamily.bound,ScaleAxes.bound,Nat.mul_zero,Nat.zero_add,C]
      using ((law x).2.2 i).2.2 0 v eqn

#print axioms normalize
end
end Bridge.Workspace.Envelope
