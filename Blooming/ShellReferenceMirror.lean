import ShellReferenceModel

namespace SaddleShell
noncomputable section
open Set
namespace LeafRef

variable {ι : Type*} (H : Ports ι) (i : ι)

def reflect (P : Point) : Point := (H.a i+H.b i-P.1,P.2.1,P.2.2)

theorem involution : Function.Involutive (reflect H i) := by
  rintro ⟨x,y,p⟩
  simp [reflect]

theorem reflect_tent (x : ℝ) : H.tent i (H.a i+H.b i-x) = H.tent i x := by
  unfold Ports.tent
  rw [show H.a i+H.b i-x-H.a i = H.b i-x by ring,
      show H.b i-(H.a i+H.b i-x) = x-H.a i by ring,min_comm]

theorem reflect_domain {P : Point} (h : P ∈ H.block (some i)) :
    reflect H i P ∈ H.block (some i) := by
  exact ⟨⟨by simp only [reflect]; linarith [h.1.2],
    by simp only [reflect]; linarith [h.1.1]⟩,⟨h.2.1.1,by
      simp only [reflect,reflect_tent]; exact h.2.1.2⟩,h.2.2⟩

theorem reflect_lateral {P : Point} (h : P ∈ lateral (L H i)) :
    reflect H i P ∈ lateral (L H i) := by
  obtain ⟨hz,hx,hy⟩ := (on_lateral H i).mp h
  apply (on_lateral H i).mpr
  exact ⟨hz,⟨by linarith [hx.2],by linarith [hx.1]⟩,by rw [reflect_tent]; exact hy⟩

theorem reflect_attach (u p : ℝ) : reflect H i (H.attach i u p) = H.attach i (1-u) p := by
  simp only [reflect,Ports.attach]
  exact Prod.ext (by ring) rfl

def mirror {α : Type*} (R : Rim (L H i) α) : Rim (L H i) α where
  edge j u p := reflect H i (R.edge j u p)
  cont j := (show Continuous (reflect H i) by unfold reflect; fun_prop).comp (R.cont j)
  depth := R.depth
  on j u p hu hp := reflect_lateral H i (R.on j u p hu hp)
  full P hp := by
    obtain ⟨j,u,hu,he⟩ := R.full _ (reflect_lateral H i hp)
    change R.edge j u P.2.2 = _ at he
    exact ⟨j,u,hu,by rw [he,involution H i P]⟩

variable {n : ℕ} {μ : ℝ}
  (hn : 2 ≤ n) (K : Fin (n+1) → Side) (F : Panel K μ) (A : Corners K μ)
  (σ : Equiv.Perm (Fin (n+1)))
  (hl : ∀ j, σ (A.left j) = σ j-1) (hr : ∀ j, σ (A.right j) = σ j+1)
  (t : ℝ) (size : Panel.Sized K μ t) (E : Placement)

def mirroredModel : Model (H.block (some i)) μ :=
  { cyclicModel H i hn K F A σ hl hr t size E with
    outline := mirror H i (reindex H i hn σ)
    incidence := fun j k u v p hu hv hp =>
      (involution H i).injective.eq_iff.trans
        ((cyclicModel H i hn K F A σ hl hr t size E).incidence j k u v p hu hv hp) }

theorem mirrored_attach (j : Fin (n+1)) (hj : σ j = 0) (u p : ℝ) :
    (mirroredModel H i hn K F A σ hl hr t size E).outline.edge j u p =
      H.attach i (1-u) p := by
  change reflect H i ((cyclicModel H i hn K F A σ hl hr t size E).outline.edge j u p) = _
  rw [cyclic_attach H i hn K F A σ hl hr t size E j hj,reflect_attach]

end LeafRef
end
end SaddleShell
