import ShellCarry

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {i j : ι} {m n : Option ι}

namespace Axes
variable (A : Axes F) {φ : ℝ} {α : ι → ℝ}

structure Safe (C : Cuts F) (α : ι → ℝ) : Prop where
  angles : ∀ i, α i ∈ Icc (4*π/9) π
  front : ∀ i j, i ≠ j → ∀ P ∈ (F.panel (some i)).front, ∀ Q ∈ (F.panel (some j)).front,
    F.η^2 ≤ sqDist (A.rotate i 0 0 (α i) P) (A.rotate j 0 0 (α j) Q)
  remote : ∀ i, ∀ P ∈ (F.panel (some i)).front, ∀ Q ∈ Cuts.Mark.bridgeFoot C,
    F.η^2 ≤ sqDist (A.rotate i 0 0 (α i) P) Q

def carry (α : ι → ℝ) : ∀ {m}, C.Mark m → Point
  | none,a => a.world 0
  | some i,a => A.swing a (α i)

theorem carry_initial (a : C.Mark m) : A.carry F.φ a = a.world 0 := by
  cases m <;> simp [carry]

theorem opposed (a b : C.Mark (some i)) (ha : ¬ a.Rear) (hb : b.Rear)
    (hφ : φ ∈ Icc (4*π/9) π) : A.swing a φ ≠ A.swing b φ := by
  obtain ⟨r,_,hr,_⟩ := A.front_ray a ha φ
  obtain ⟨s,hs,hs',_⟩ := A.back_ray b hb φ
  intro h
  apply (opposite_layers (F.panel none).positive (F.layer_bound i) hφ hs
    (show (0:ℝ) ≤ 0 from le_rfl) r 0).2.2.2
  exact hr.symm.trans ((congrArg (F.proj i) h).trans hs')

theorem same_leaf (a b : C.Mark (some i)) (hφ : φ ∈ Icc (4*π/9) π)
    (he : A.swing a φ = A.swing b φ) :
    ∀ θ, A.swing a θ = A.swing b θ := by
  by_cases ha : a.Rear <;> by_cases hb : b.Rear
  · simp only [swing,ha,hb,ite_true] at he ⊢
    rw [A.rotate_inj i _ _ _ he]
    exact fun _ => rfl
  · exact (A.opposed b a hb ha hφ he.symm).elim
  · exact (A.opposed a b ha hb hφ he).elim
  · simp only [swing,ha,hb,ite_false] at he ⊢
    rw [A.rotate_inj i _ _ _ he]
    exact fun _ => rfl

theorem different_leaves (h : A.Safe C α) (hne : i ≠ j)
    (a : C.Mark (some i)) (b : C.Mark (some j)) :
    A.swing a (α i) ≠ A.swing b (α j) := by
  obtain ⟨P,hP,hp⟩ := A.swing_tube a (α i)
  obtain ⟨Q,hQ,hq⟩ := A.swing_tube b (α j)
  exact leaf_tubes (F.panel none).F.small F.far (h.front i j hne P hP Q hQ) hp hq

theorem root_contact (h : A.Safe C α) (a : C.Mark none) (b : C.Mark (some i))
    (he : a.world 0 = A.swing b (α i)) : ∀ θ, a.world 0 = A.swing b θ := by
  have ht := (F.panel none).positive
  have hφ := h.angles i
  have hD := F.layer_bound i
  have hid := congrArg (F.proj i) he
  by_cases h0 : a.height = 0
  · obtain ⟨u,hu,hu'⟩ := a.root_front h0 i
    by_cases hb : b.Rear
    · obtain ⟨s,hs,hs',_⟩ := A.back_ray b hb (α i)
      exact ((opposite_layers ht hD hφ hs (show (0:ℝ) ≤ 0 from le_rfl) 0 u).2.1
        (hu'.symm.trans (hid.trans hs'))).elim
    · obtain ⟨r,hr,hr',stat⟩ := A.front_ray b hb (α i)
      have hrel : ray 0 0 (α i) r = (0+u,0) := by
        rw [zero_add]
        exact (hu'.symm.trans (hid.trans hr')).symm
      have hfix := stat (own_layer hr hu hφ hrel).1
      exact fun θ => he.trans ((hfix _).trans (hfix θ).symm)
  by_cases ha : a.Rear
  · obtain ⟨v,hv,hv'⟩ := a.root_rear ha i
    by_cases hb : b.Rear
    · obtain ⟨s,hs,hs',stat⟩ := A.back_ray b hb (α i)
      have hfix := stat (own_layer hs hv hφ (hv'.symm.trans (hid.trans hs')).symm).1
      exact fun θ => he.trans ((hfix _).trans (hfix θ).symm)
    · obtain ⟨r,_,hr,_⟩ := A.front_ray b hb (α i)
      exact ((opposite_layers ht hD hφ (show (0:ℝ) ≤ 0 from le_rfl) hv r 0).2.2.1
        (hv'.symm.trans (hid.trans hr)).symm).elim
  obtain ⟨P,hP,hp⟩ := A.swing_tube b (α i)
  obtain ⟨Q,hQ,hq⟩ := a.bridge_tube h0 ha
  exact (leaf_tubes (F.panel none).F.small F.far (h.remote i P hP Q hQ) hp hq he.symm).elim

theorem co_contact (h : A.Safe C α) (a : C.Mark m) (b : C.Mark n)
    (he : A.carry α a = A.carry α b) : ∀ β, A.carry β a = A.carry β b := by
  intro β
  cases m <;> cases n
  · exact he
  · exact A.root_contact h a b he _
  · exact (A.root_contact h b a he.symm _).symm
  · rename_i i j
    by_cases hne : i = j
    · subst j
      exact A.same_leaf a b (h.angles i) he _
    exact (A.different_leaves h hne a b he).elim

theorem co_original (h : A.Safe C α) (a : C.Mark m) (b : C.Mark n)
    (he : A.carry α a = A.carry α b) :
    (F.panel m).physical a.pos = (F.panel n).physical b.pos := by
  have hh := A.co_contact h a b he F.φ
  rw [A.carry_initial,A.carry_initial] at hh
  exact a.original b ⟨le_rfl,zero_le_one⟩ hh

theorem co_rigid (α : ι → ℝ) (a b : C.Mark m)
    (he : a.mode = b.mode) (hl : m = none ∨ (a.Rear ↔ b.Rear)) :
    sqDist (A.carry α a) (A.carry α b) = sqDist (a.world 1) (b.world 1) := by
  rw [← a.rigid b he (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)]
  cases m with
  | none => rfl
  | some i =>
    have h := hl.resolve_left (by simp)
    by_cases ha : a.Rear
    · simp only [carry,swing,ha,h.mp ha,ite_true]
      exact A.rotate_rigid i (F.dx i) (F.panel none).t (α i) (a.world 0) (b.world 0)
    · have hb : ¬ b.Rear := mt h.mpr ha
      simp only [carry,swing,ha,hb,ite_false]
      exact A.rotate_rigid i 0 0 (α i) (a.world 0) (b.world 0)

theorem carry_cont {f : ℝ → ι → ℝ} (hc : ∀ i, Continuous (fun u => f u i))
    (a : C.Mark m) : Continuous (fun u => A.carry (f u) a) := by
  cases m with
  | none => exact continuous_const
  | some i => exact (A.swing_cont a).comp (hc i)

end Axes
end
end SaddleShell
