import SquareRim
import ShellReferenceCycle
noncomputable section
namespace SaddleShell.Square
open LeafRef

variable {n : ℕ} {j k : Fin (n+1)} {u v : ℝ}

theorem arc_top (u x p : ℝ) :
    arc (3*u) p = (x,1,p) ↔ (u = 1 ∧ x = 0) ∨ (u = 0 ∧ x = 1) := by
  unfold arc
  split_ifs <;> simp only [Prod.mk.injEq] <;> grind

theorem zero_top (hk : k ≠ 0) (hv : v ∈ UnitRange) (p : ℝ) :
    edge (0 : Fin (n+1)) u p = edge k v p ↔ Cyclic 0 k u v := by
  have hn : 0 < n := by omega
  have h : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨hl,hr⟩ := surround hk hv
  simp only [edge,ite_true,hk,ite_false,arc_top]
  change (u = 1 ∧ (run k v - 1)/(n:ℝ) = 0) ∨ (u = 0 ∧ (run k v - 1)/(n:ℝ) = 1) ↔ _
  rw [div_eq_iff h,div_eq_iff h,zero_mul,one_mul,sub_eq_zero,sub_eq_iff_eq_add,hl,hr]
  unfold Cyclic
  grind

theorem edge_eq (hn : 0 < n) (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) (p : ℝ) :
    edge j u p = edge k v p ↔ Cyclic j k u v := by
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k
      have h : (0:Fin (n+1)) ≠ 0+1 := by
        intro he
        have e := congrArg Fin.val he
        rw [Fin.val_add_one] at e
        simp [hn.ne'] at e
      constructor
      · intro e
        simp only [edge,ite_true] at e
        exact .inl ⟨rfl,by linarith [arc_inj e]⟩
      · rintro (⟨_,rfl⟩|⟨e,_⟩|⟨e,_⟩)
        · rfl
        · exact (h e).elim
        · exact (h e).elim
    exact zero_top hk hv p
  by_cases hk : k = 0
  · subst k
    rw [eq_comm,cyclic_symm]
    exact zero_top hj hu p
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [← run_eq hj hk hu hv]
  simp only [edge,hj,hk,ite_false,Prod.mk.injEq,and_true,div_left_inj₀ h,run]
  constructor <;> intro <;> linarith

theorem incidence {μ : ℝ} {K : Fin (n+1) → Side} (A : Corners K μ)
    (hl : ∀ j, A.left j = j-1) (hr : ∀ j, A.right j = j+1) :
    Cyclic j k u v ↔ ((j = k ∧ u = v) ∨ (A.endpoint j k u ∧ A.endpoint k j v)) := by
  have h := A.distinct j
  rw [hl,hr] at h
  have neq : ¬ (k+1 = j ∧ j+1 = k) := by
    rintro ⟨h1,h2⟩
    apply h
    rw [← h2] at h1
    exact sub_eq_iff_eq_add.mpr h1.symm
  unfold Cyclic Corners.endpoint
  rw [hl,hl,hr,hr,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  grind

def model (hn : 0 < n) {μ : ℝ} (K : Fin (n+1) → Side) (F : Panel K μ)
    (A : Corners K μ) (hl : ∀ j, A.left j = j-1) (hr : ∀ j, A.right j = j+1)
    (t : ℝ) (size : Panel.Sized K μ t) (E : Placement) : Model box3 μ where
  n := n
  K := K
  F := F
  A := A
  k := 3
  L := L
  reference := basis
  domain := exact_box
  outline := rim hn
  incidence _ _ _ _ _ hu hv _ := (edge_eq hn hu hv _).trans (incidence A hl hr)
  t := t
  size := size
  E := E

end SaddleShell.Square
