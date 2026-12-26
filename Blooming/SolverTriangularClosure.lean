import SolverTriangularTrace
import SolverTriangularAxisAnchor

namespace Bridge.Workspace.Triangular.LocalAxis
open Filter Topology
open BoxCut (projectTo)
noncomputable section

def Anchor (M N : ℕ) (g : ℕ → ℕ → ℝ) (a y : ℝ) :=
  ∃ r ≤ M, (∃ t, endpoint M N g r a t ≠ 0) ∧ endpoint M N g r a y = 0

variable {n : ℕ}

def Saturated (m : Menu.Book n) (M N : Fin n → ℕ) (q : Fin n → Fin n → Polar.Table) :=
  ∀ (k i : Fin n) (lt : k.val < i.val) z y,
    (menu lt (M k) (N k) (q k i)).Root z y → (m i).Root z y

variable {m : Menu.Book n} {M N : Fin n → ℕ} {q : Fin n → Fin n → Polar.Table}
    {k : Fin n} {z : Fin k.val → ℝ} {y : Fin n → ℝ}

theorem Saturated.trace (sat : Saturated m M N q)
    (pins : Menu.Pins m k z) (before : projectTo k.isLt.le y = z)
    (cut : (m k).Root z (y k))
    (after : ∀ i : Fin n, k.val < i.val →
      Anchor (M k) (N k) (axis (M k) (N k) (q k i) z) (y k) (y i)) :
    Menu.Trace m y := by
  subst z
  intro i
  rcases lt_trichotomy i.val k.val with lt|eq|gt
  · exact pins i lt
  · exact (Fin.ext eq : i = k).symm ▸ cut
  · obtain ⟨r,hr,h,e⟩ := after i gt
    exact sat k i gt _ _ (root (lt:=gt) (z:=projectTo i.isLt.le y) hr h e)

theorem Saturated.limit_trace (sat : Saturated m M N q)
    (pins : Menu.Pins m k z) (before : projectTo k.isLt.le y = z)
    (cut : (m k).Root z (y k))
    (live : ∀ i, Live (M k) (N k) (axis (M k) (N k) (q k i) z))
    {Y : Type} {F : Filter Y} [F.NeBot] {t : Y → ℝ} {v : Y → Fin n → ℝ}
    (ht : Tendsto t F (𝓝 (y k))) (hv : Tendsto v F (𝓝 y))
    (ne : ∀ᶠ j in F, t j ≠ y k)
    (law : ∀ i, ∀ᶠ j in F,
      Extremum.twoValue (N k) (M k) (axis (M k) (N k) (q k i) z) (t j) (v j i) = 0) :
    Menu.Trace m y := by
  exact sat.trace pins before cut fun i _ =>
    limit (live i) ht (tendsto_pi_nhds.mp hv i) ne (law i)

#print axioms Saturated.limit_trace
end
end Bridge.Workspace.Triangular.LocalAxis
