import SolverScaleCut
import SolverScaledInput
import SolverAxisSection
import SolverJetFamily

namespace Bridge.Workspace.Param
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open Emit (ones)
open SectionTerms (locus onVector)
noncomputable section

def degrees {n : ℕ} (M N : ℕ) (g : Fin n → Polar.Table) :=
  fun i => ScaleFamily.d M N (g i)

theorem trimmed {n M N : ℕ} {g : Fin n → Polar.Table} {t : ℝ} {z : Fin n → ℝ} :
    Fits M (degrees M N g) g t z ↔ ∀ i, Bivariate M N (g i) t (z i) = 0 := by
  apply forall_congr'
  intro i
  rw [← JetFamily.trim M N]
  rfl

theorem live_rows {n M N : ℕ} {g : Fin n → Polar.Table} (nz : ∀ i, BivarNZ M N (g i)) :
    ∀ i, BivarNZ M (degrees M N g i) (g i) :=
  fun i => ⟨_,le_rfl,ScaleFamily.d_live (nz i)⟩

variable {X : Type} {s : X → Word} {n M N : X → ℕ} {P h : X → LeanCanny.ETR.Term}
    {g : ∀ x, Fin (n x) → Polar.Table}

theorem joint_cut (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits))
    (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (nz : ∀ x i, BivarNZ (M x) (N x) (g x i)) :
    ∃ K q, Short s K ∧ PolyAccess s q ∧ ∀ x, q x ≠ 0 ∧ natDegree (q x) ≤ K x ∧
      ∀ I : Set ℝ, (∀ t ∈ I, (q x).eval t ≠ 0) →
        TestGap (M x) (degrees (M x) (N x) (g x)) (g x) (P x) (h x) I := by
  obtain ⟨R,U,d,C,p,e,hR,hU,hd,_,pos,hp',he,de,dp,eval⟩ := ScaledInput.input hn hp hh
  let D := fun x => 2*(N x+d x)
  have hD : Short s D := (Short.const s 2).mul (hN.add hd)
  obtain ⟨hK,q,hq,cut⟩ := Scale.test_cut (G:=g) (p:=p) (e:=e)
    (test:=fun x => sliceCost (n x) (P x) (h x)) hn hM hN hR hU hD hg nz hp' he
    (by intro x; unfold D; omega) (fun _ => ⟨_,rfl⟩)
    (fun x l hl => (de x l hl).trans (by unfold D; omega)) (fun x l _ => dp x l) pos eval
  refine ⟨_,q,hK,hq,fun x => ⟨(cut x).1,(cut x).2.1,?_⟩⟩
  intro I clear t ht
  simpa only [trimmed] using (cut x).2.2 t (clear t ht)

#print axioms joint_cut
end
end Bridge.Workspace.Param
