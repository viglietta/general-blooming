import GateShellEnds
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {T : Tree (Panel q B) μ t} (X : Actual m T)
    {p : Point} {r : Bool} {k l : Edges T}

variable (G : T.Physical) (s : T.Safe 0)
include G s
theorem seam {i j : Panel q B} (ne : i ≠ j) {J : Joint}
    {F : J.Fit (T.plate i) (T.plate j)} (S : F.Seam)
    (left : ∀ b, 0 < ((T.plate i).K (other S.root b)).shift)
    (right : ∀ b, 0 < ((T.plate j).K (other S.tip b)).shift)
    (h : ∃ d, IsCorner (X.polygon d) p)
    (l : p ∈ (T.plate i).line F.parent (level r)) : At X p := by
  have both : p ∈ ((T.plate i).base r).polygon ∩ ((T.plate j).base r).polygon := by
    rw [S.common]
    exact l
  have cr : IsCorner ((T.plate i).base r).polygon p := by
    rw [← X.polygon_base]
    exact X.incident_corner G s h _ (by rw [X.polygon_base];exact both.1)
  obtain ⟨b,eb⟩ := is_end S.root l cr
  let u : Edges T := ⟨i,other S.root b,left b⟩
  let v : Edges T := ⟨j,other S.tip b,right b⟩
  have diff : u ≠ v := fun e => ne (congrArg Sigma.fst e)
  have nb : X.layout.base r u.1 ≠ X.layout.base r v.1 :=
    fun e => ne (congrArg Prod.snd (Sum.inl.inj e))
  have ribs (a : Bool) : S.root.atWorld (level b) (level a) ∈
      X.polygon (X.layout.strip u) ∩ X.polygon (X.layout.strip v) := by
    rw [X.polygon_strip,X.polygon_strip]
    refine ⟨other_strip S.root b a (left b),?_⟩
    rw [S.joint]
    exact other_strip S.tip b a (right b)
  refine ⟨r,u,v,diff,?_,?_,.inr ?_,near X G r u,near X G r v,?_,fun e => (nb e).elim⟩
  · have a := ribs r
    rw [eb] at a
    apply cover_four X G s nb Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      (fun e => diff (Sum.inl.inj (Sum.inr.inj e))) _ _ a.1 a.2
    · rw [X.polygon_base]; exact both.1
    rw [X.polygon_base]; exact both.2
  · intro d
    have e := (T.plate i).physical_inj (d (ribs false) (ribs true))
    exact zero_ne_one (congrArg (fun x : Point => x.2.2) e)
  · rw [touch,X.polygon_base,X.polygon_base]
    change ¬(((T.plate i).base r).polygon ∩ ((T.plate j).base r).polygon).Subsingleton
    rw [S.common]
    exact long (G.sized _) _ _
  intro _
  constructor
  · rw [touch,X.polygon_base,X.polygon_strip]
    exact not_not.mpr (separate_parent F r (other_ne S.tip b) (right b))
  rw [touch,X.polygon_base,X.polygon_strip]
  exact not_not.mpr (separate_child F r (other_ne S.root b) (left b))

end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
