import SolverBookHingeSpread
import SolverBookHingeCert

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

namespace Template.Track
variable {M : Template I} {f : M.Fits μ} {D : Track I}
    {x y : Bay I} {P Q : Point} {p q : ℝ}

def Echo (D : Track I) (M : Template I) (f : M.Fits μ) (x y : Bay I) :=
  ∀ p q P Q, (M.port f x).Released p P → (M.port f y).Released q Q →
    (D.pose M f p x).f P = (D.pose M f q y).f Q →
      (M.port f x).M.E.f P = (M.port f y).M.E.f Q

theorem Echo.symm (u : Echo D M f x y) : Echo D M f y x :=
  fun q p Q P a b e => (u p q P Q b a e.symm).symm

theorem avoid {n m : ℕ} {A : Mounted n} {C : Mounted m} (v : 0 < μ)
    (a : Mounted.Near A P μ) (b : Mounted.Near C Q μ) (z : Mounted.Wide A C μ)
    (w : P = Q) : False := z.separate v a (w.symm ▸ b)

namespace Validated
variable (h : Validated D M f)
include h

theorem seam (i : Option (BorderL I)) (j : Option (BorderR I)) :
    Echo D M f (.right j) (.left i) := by
  intro p q P Q a b w
  exact (M.spineArm f).unroll h.links.spine h.spine h.base a.level b.level
    (a.limit f.seam (M.spineArm f).joint.root (Bay.east (M.wrap f) j none))
    (b.limit f.seam (M.spineArm f).joint.leaf (Bay.west (M.wrap f) i none)) w

theorem bladeL (i : Option (BorderL I)) (j : A I) (u : Option (RailEnd (rowTurns j))) :
    Echo D M f (.left i) (.row j u) := by
  intro p q P Q a b w
  exact h.row_meet j a.level b.level
    (a.limit (f.rows j) (M.rowArm f j).joint.root (Bay.west (M.wrap f) i (some j)))
    (b.limit (f.rows j) (M.rowArm f j).joint.leaf (Bay.row_bar (M.wrap f) j u)) w

theorem bladeR (i : Option (BorderR I)) (j : B I) (u : Option (RailEnd (colTurns j))) :
    Echo D M f (.right i) (.col j u) := by
  intro p q P Q a b w
  exact (M.colArm f j).unroll (h.links.east j) (h.col j) (h.east j) a.level b.level
    (a.limit (f.cols j) (M.colArm f j).joint.root (Bay.east (M.wrap f) i (some j)))
    (b.limit (f.cols j) (M.colArm f j).joint.leaf (Bay.col_bar (M.wrap f) j u)) w

variable (r : D.Spaced M μ)
include r

theorem fansL (i j : A I) (u : Option (RailEnd (rowTurns i))) (v : Option (RailEnd (rowTurns j))) :
    Echo D M f (.row i u) (.row j v) := by
  intro p q P Q a b w
  by_cases z : i = j
  · subst j
    obtain ⟨_,s,t⟩ := h.row_layers i
    exact congrArg (M.row i).E.f (t.resolve s a.level b.level w).2
  exact (avoid f.seam.small.1 (nearRow h.links a) (nearRow h.links b) (r.rows i j z) w).elim

theorem fansR (i j : B I) (u : Option (RailEnd (colTurns i))) (v : Option (RailEnd (colTurns j))) :
    Echo D M f (.col i u) (.col j v) := by
  intro p q P Q a b w
  by_cases z : i = j
  · subst j
    obtain ⟨_,s,t⟩ := h.col_layers i
    exact congrArg (M.col i).E.f (t.resolve s a.level b.level w).2
  exact (avoid f.seam.small.1 (nearCol h.links a) (nearCol h.links b) (r.cols i j z) w).elim

theorem all (x y : Bay I) : Echo D M f x y := by
  have g := f.seam.small.1
  have c (i j u v) : Echo D M f (.row i u) (.col j v) :=
    fun _ _ _ _ a b w =>
      (avoid g (nearRow h.links a) (nearCol h.links b) (r.cross i j) w).elim
  have l (i j u) : Echo D M f (.left i) (.col j u) :=
    fun _ _ _ _ a b w =>
      (avoid g (nearL h.links a) (nearCol h.links b) (r.east j) w).elim
  have t (i j u) : Echo D M f (.row i u) (.right j) :=
    fun _ _ _ _ a b w =>
      (avoid g (nearRow h.links a) (nearR b) (r.west i) w).elim
  cases x <;> cases y
  · exact fun _ _ _ _ a b w => congrArg M.L.E.f
      (h.left_layers.resolve h.positive a.level b.level w).2
  · exact (h.seam _ _).symm
  · exact h.bladeL _ _ _
  · exact l _ _ _
  · exact h.seam _ _
  · exact fun _ _ _ _ _ _ w => w
  · exact (t _ _ _).symm
  · exact h.bladeR _ _ _
  · exact (h.bladeL _ _ _).symm
  · exact t _ _ _
  · exact h.fansL r _ _ _ _
  · exact c _ _ _ _
  · exact (l _ _ _).symm
  · exact (h.bladeR _ _ _).symm
  · exact (c _ _ _ _).symm
  exact h.fansR r _ _ _ _

#print axioms all
end Validated
end Template.Track
end TriangleTree.Book.Jacket
