import SolverContactRadiusEliminate
import SolverContactRadiusRecover
import SolverContactRadiusSelect

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom Finset
open Triangular.LocalAxis (rows Live)
open Emit (ones)
noncomputable section

def Covers (k M N H : ℕ) (p : Poly) (c : Polar.Table) (A : ℕ) (G : Polar.Table) :=
  Param.BivarNZ H H G ∧
  ∀ z : Fin k → ℝ, (∀ i, p.eval (z i) = 0) → Live M N (rows M c A z) →
    ∀ v t, Extremum.twoValue N M (rows M c A z) v t = 0 → Param.Bivariate H H G v t = 0

theorem transfer {k M N d A : ℕ} {p : Poly} {c q : Polar.Table}
    (h : raw k M N d p c A q) :
    Covers k M N (width k M N d) p c A (select (width k M N d) (height k M d) q) := by
  let H := width k M N d
  let K := height k M d
  let j := idx H K q
  let T (w : ℝ × ℝ) (i : ℕ) := if i = 0 then w.1 else w.2
  let C (b : ℕ) (w : ℝ × ℝ) := Param.Bivariate H H (pack H (fun u => q u b)) w.1 w.2
  have eq (b : ℕ) (w : ℝ × ℝ) : C b w = Polar.row 2 H q (T w) b := by
    simpa only [T,ite_eq_left rfl,ite_eq_right Nat.one_ne_zero] using pack_eval H q b (T w)
  have cont (b : ℕ) : Continuous (C b) := by
    let r (l i : ℕ) := ((pack H (fun u => q u b) l i : ℤ) : ℝ)
    change Continuous (fun w : ℝ × ℝ => ∑ l ∈ range (H+1), value H (r l) w.1 * w.2^l)
    exact continuous_finsetSum (f:=fun l (w : ℝ × ℝ) => value H (r l) w.1 * w.2^l) (range (H+1)) fun l _ =>
      ((value_cont H (r l)).comp continuous_fst).mul (continuous_snd.pow l)
  obtain ⟨hj,live,low⟩ := select_ok h.1
  obtain ⟨a,ha,law⟩ := h.2
  refine ⟨live,?_⟩
  intro z roots nz v t zero
  have test (w : ℝ × ℝ) : ∃ y,
      value K (fun b => C b w) y = 0 ∧ y^(order k M d + 1) =
        a * Extremum.twoValue N M (rows M c A z) w.1 w.2 := by
    obtain ⟨y,hy,vy⟩ := law z roots (T w)
    refine ⟨y,?_,vy⟩
    simp only [eq]
    exact hy
  exact recover (j:=j) hj cont (fun b hb w => (eq b w).trans (low b hb _)) ha nz test v t zero

variable {X : Type} {s : X → Word} {k M N d A : X → ℕ} {p : X → Poly} {c : X → Polar.Table}

theorem single (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (h : RootList s p d) (hc : Walk.Entries s c) (hA : Short s A) :
    ∃ G, Walk.Entries s G ∧ ∀ x, Covers (k x) (M x) (N x)
      (width (k x) (M x) (N x) (d x)) (p x) (c x) (A x) (G x) := by
  obtain ⟨q,hq,law⟩ := eliminate (c:=c) hk hM hN h hc hA
  obtain ⟨_,hH,hK⟩ := bounds hk hM hN h.degree
  exact ⟨fun x => select (width (k x) (M x) (N x) (d x)) (height (k x) (M x) (d x)) (q x),
    select_space (q:=q) hH hK hq,fun x => transfer (law x)⟩

#print axioms single
end
end Bridge.Workspace.Envelope
