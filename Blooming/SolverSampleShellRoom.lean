import SolverSampleShellRange

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Mounted
open Polygon Set Filter Topology
variable {n m : ℕ} {A : Mounted n} {C : Mounted m}

def Gap (A : Mounted n) (C : Mounted m) (μ : ℝ) :=
  ∀ P ∈ A.sheet, ∀ Q ∈ C.sheet, 23*SaddleShell.radius μ ≤ dist P Q

theorem gap (h : Disjoint A.sheet C.sheet) : ∀ᶠ μ : ℝ in 𝓝 0, Gap A C μ := by
  have l : Continuous (fun x : Point × Point => dist x.1 x.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨c,p,e⟩ := bounded_below (A.compact.prod C.compact) l
    (fun x k => dist_pos.mpr (fun w => Set.disjoint_left.mp h (w ▸ k.1) k.2))
  have r : ∀ᶠ μ : ℝ in 𝓝 0, 23*μ^8 < c :=
    (show Continuous (fun μ : ℝ => 23*μ^8) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using p))
  refine r.mono fun μ v P a Q b => le_trans ?_ (e (P,Q) ⟨a,b⟩)
  have d : SaddleShell.radius μ = μ^8 := by
    by_cases z : μ = 0
    · simp [SaddleShell.radius,z]
    rw [SaddleShell.radius,div_eq_iff (pow_ne_zero 2 z),show (10:ℕ) = 8+2 by decide,pow_add]
  rw [d]
  exact v.le

theorem Gap.restrict (g : Gap A C μ)
    (p : ∃ U ∈ A.sheet, dist P U ≤ 11*SaddleShell.radius μ)
    (q : ∃ V ∈ C.sheet, dist Q V ≤ 11*SaddleShell.radius μ) :
    SaddleShell.radius μ ≤ dist P Q := by
  obtain ⟨U,a,x⟩ := p
  obtain ⟨V,b,y⟩ := q
  rw [dist_comm P U] at x
  linarith only [g U a V b,x,y,dist_triangle U P V,dist_triangle P Q V]

variable {s : Fin (n+1) → ℝ} {t : Fin (m+1) → ℝ}
  {x : A.shape.Fits μ} {y : C.shape.Fits μ}
  {h : Bounded μ s} {k : Bounded μ t}

theorem stretch (w : 0 < μ) (p : ∃ U ∈ A.sheet, dist P U ≤ 10*SaddleShell.radius μ) :
    ∃ U ∈ A.sheet, dist P U ≤ 11*SaddleShell.radius μ := by
  obtain ⟨U,a,q⟩ := p
  exact ⟨U,a,by linarith only [q,SaddleShell.radius_pos w]⟩

theorem Gap.apart (g : Gap A C μ) :
    Disjoint (Block.solid (A.add x s h)) (Block.solid (C.add y t k)) := by
  refine Set.disjoint_left.mpr fun P a b => ?_
  have z := g.restrict (stretch x.small.1 (A.tube a)) (stretch x.small.1 (C.tube b))
  rw [dist_self] at z
  exact (SaddleShell.radius_pos x.small.1).not_ge z

#print axioms gap
#print axioms Gap.apart
end Mounted
end TriangleTree.Book.Jacket
