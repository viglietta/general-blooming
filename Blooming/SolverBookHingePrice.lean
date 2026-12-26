import SolverBookHingePower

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

def Priced (D : Track I) (M : Template I) (f : M.Fits μ) (x y : Bay I) :=
  ∀ p q P Q, (M.port f x).Released p P → (M.port f y).Released q Q →
    Cost μ ((M.port f x).M.E.f P) ((M.port f y).M.E.f Q)
      ((D.pose M f p x).f P) ((D.pose M f q y).f Q)

theorem Priced.symm (u : Priced D M f x y) : Priced D M f y x :=
  fun q p Q P a b => (u p q P Q b a).symm

theorem apart {n m : ℕ} {A : Mounted n} {C : Mounted m} (v : 0 < μ)
    (a : Mounted.Near A P μ) (b : Mounted.Near C Q μ) (z : Mounted.Wide A C μ)
    {U V : Point} : Cost μ U V P Q := by
  obtain ⟨X,x,l⟩ := a
  obtain ⟨Y,y,s⟩ := b
  rw [dist_comm] at l
  right; left
  linarith only [z X x Y y,l,s,dist_triangle X P Y,dist_triangle P Q Y,SaddleShell.radius_pos v]

namespace Powered
variable (h : Powered D M f)
include h

theorem seam (i : Option (BorderL I)) (j : Option (BorderR I)) :
    Priced D M f (.right j) (.left i) := by
  intro p q P Q a b
  right; right
  exact (M.spineArm f).cost h.links.spine h.spine h.first b.level
    (a.limit f.seam (M.spineArm f).joint.root (Bay.east (M.wrap f) j none))
    (b.limit f.seam (M.spineArm f).joint.leaf (Bay.west (M.wrap f) i none))

theorem bladeL (i : Option (BorderL I)) (j : A I) (u : Option (RailEnd (rowTurns j))) :
    Priced D M f (.left i) (.row j u) := by
  intro p q P Q a b
  exact h.cross_cost j (Station.binary a rfl) (Station.binary b rfl) a.level b.level
    (a.limit (f.rows j) (M.rowArm f j).joint.root (Bay.west (M.wrap f) i (some j)))
    (b.limit (f.rows j) (M.rowArm f j).joint.leaf (Bay.row_bar (M.wrap f) j u))

theorem bladeR (i : Option (BorderR I)) (j : B I) (u : Option (RailEnd (colTurns j))) :
    Priced D M f (.right i) (.col j u) := by
  intro p q P Q a b
  right; right
  exact (M.colArm f j).cost (h.links.east j) (h.col j) (h.third j) b.level
    (a.limit (f.cols j) (M.colArm f j).joint.root (Bay.east (M.wrap f) i (some j)))
    (b.limit (f.cols j) (M.colArm f j).joint.leaf (Bay.col_bar (M.wrap f) j u))

variable (r : D.Spaced M μ)
include r

theorem fansL (i j : A I) (u : Option (RailEnd (rowTurns i))) (v : Option (RailEnd (rowTurns j))) :
    Priced D M f (.row i u) (.row j v) := by
  intro p q P Q a b
  by_cases z : i = j
  · subst j
    obtain ⟨_,s,t⟩ := h.row_sep i
    exact same_cost (Station.binary a rfl) (Station.binary b rfl) (reserve f.seam).1
      t s a.level b.level (M.row i).E
  exact apart f.seam.small.1 (nearRow h.links a) (nearRow h.links b) (r.rows i j z)

theorem fansR (i j : B I) (u : Option (RailEnd (colTurns i))) (v : Option (RailEnd (colTurns j))) :
    Priced D M f (.col i u) (.col j v) := by
  intro p q P Q a b
  by_cases z : i = j
  · subst j
    exact same_cost (Station.binary a rfl) (Station.binary b rfl) (reserve f.seam).1
      ((M.colArm f i).height (h.col i)) (h.third i) a.level b.level (M.col i).E
  exact apart f.seam.small.1 (nearCol h.links a) (nearCol h.links b) (r.cols i j z)

theorem all (x y : Bay I) : Priced D M f x y := by
  have g := f.seam.small.1
  have c (i j u v) : Priced D M f (.row i u) (.col j v) :=
    fun _ _ _ _ a b =>
      apart g (nearRow h.links a) (nearCol h.links b) (r.cross i j)
  have l (i j u) : Priced D M f (.left i) (.col j u) :=
    fun _ _ _ _ a b =>
      apart g (nearL h.links a) (nearCol h.links b) (r.east j)
  have t (i j u) : Priced D M f (.row i u) (.right j) :=
    fun _ _ _ _ a b =>
      apart g (nearRow h.links a) (nearR b) (r.west i)
  cases x <;> cases y
  · exact fun _ _ _ _ a b => same_cost (Station.binary a rfl)
      (Station.binary b rfl) (reserve f.seam).1 h.left_layers h.first a.level b.level M.L.E
  · exact (h.seam _ _).symm
  · exact h.bladeL _ _ _
  · exact l _ _ _
  · exact h.seam _ _
  · exact fun _ _ _ _ _ _ => self_cost (reserve f.seam).1 M.R.E M.R.E _ _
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
end Powered
end Template.Track
end TriangleTree.Book.Jacket
