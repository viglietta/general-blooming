import ShellReferenceOutline

namespace SaddleShell
noncomputable section
namespace LeafRef

variable {ι : Type*} (H : Ports ι) (i : ι) {n : ℕ} {μ : ℝ}
  (hn : 2 ≤ n) (K : Fin (n+1) → Side) (F : Panel K μ) (A : Corners K μ)

def cyclicModel (σ : Equiv.Perm (Fin (n+1)))
    (hl : ∀ j, σ (A.left j) = σ j-1) (hr : ∀ j, σ (A.right j) = σ j+1)
    (t : ℝ) (size : Panel.Sized K μ t) (E : Placement) : Model (H.block (some i)) μ where
  n := n
  K := K
  F := F
  A := A
  k := 2
  L := L H i
  reference := reference H i
  domain := domain H i
  outline := reindex H i hn σ
  incidence j k _ _ p hu hv _ :=
    (outline_eq H i hn (σ j) (σ k) (p := p) hu hv).trans (endpoint_eq A σ hl hr j k)
  t := t
  size := size
  E := E

theorem cyclic_attach (σ : Equiv.Perm (Fin (n+1)))
    (hl : ∀ j, σ (A.left j) = σ j-1) (hr : ∀ j, σ (A.right j) = σ j+1)
    (t : ℝ) (size : Panel.Sized K μ t) (E : Placement) (j : Fin (n+1)) (hj : σ j = 0)
    (u p : ℝ) :
    (cyclicModel H i hn K F A σ hl hr t size E).outline.edge j u p = H.attach i u p := by
  change (outline H i hn).edge (σ j) u p = _
  rw [hj,bottom]

def reverseNum (n : ℕ) : Equiv.Perm (Fin (n+1)) :=
  ⟨fun j => -j,fun j => -j,neg_neg,neg_neg⟩

variable (hl : ∀ j, A.left j = j+1) (hr : ∀ j, A.right j = j-1)
  (t : ℝ) (size : Panel.Sized K μ t) (E : Placement)

def model : Model (H.block (some i)) μ :=
  cyclicModel H i hn K F A (reverseNum n)
    (by
      intro j
      change -(A.left j) = -j-1
      rw [hl,neg_add_rev,sub_eq_add_neg]
      exact add_comm _ _)
    (by
      intro j
      change -(A.right j) = -j+1
      rw [hr,neg_sub,sub_eq_add_neg]
      exact add_comm _ _)
    t size E

theorem model_attach (u p : ℝ) :
    (model H i hn K F A hl hr t size E).outline.edge 0 u p = H.attach i u p := by
  change (outline H i hn).edge (-0) u p = _
  rw [neg_zero,bottom]

def directModel (ha : ∀ j, A.left j = j-1) (hb : ∀ j, A.right j = j+1) :
    Model (H.block (some i)) μ :=
  cyclicModel H i hn K F A (Equiv.refl _) ha hb t size E

end LeafRef
end
end SaddleShell
