import ShellReferenceRoof

namespace SaddleShell
noncomputable section
open Set
namespace LeafRef

variable {ι : Type*} (H : Ports ι) (i : ι) {n : ℕ} {u v p : ℝ}

def outline (hn : 2 ≤ n) : Rim (L H i) (Fin (n+1)) where
  edge j u p := if j = 0 then H.attach i u p else top H i n (run j u) p
  cont := by
    intro j
    by_cases hj : j = 0
    · simp only [hj,ite_true,Ports.attach]; fun_prop
    · simp only [hj,ite_false,top,run,Ports.tent,topX,step]; fun_prop
  depth := by intro j u p; split <;> rfl
  on := by
    intro j u p hu hp
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      exact (on_lateral H i).mpr ⟨hp,attached H i (p := p) hu,.inl rfl⟩
    · rw [ite_eq_right hj]
      exact (on_lateral H i).mpr ⟨hp,topX_in H i hn (run_range hj hu),.inr rfl⟩
  full := by
    rintro ⟨x,y,p⟩ h
    obtain ⟨_,hx,hy⟩ := (on_lateral H i).mp h
    rcases hy with rfl|rfl
    · obtain ⟨u,hu,he⟩ := attach_onto H i hx p
      exact ⟨0,u,hu,by rw [ite_eq_left rfl]; exact he⟩
    · obtain ⟨q,hq,hx⟩ := topX_onto H i hn hx
      obtain ⟨j,hj,u,hu,he⟩ := run_surj (by omega) hq
      refine ⟨j,u,hu,?_⟩
      simp only [ite_eq_right hj,top,he,hx]

theorem bottom (hn : 2 ≤ n) (u p : ℝ) :
    (outline H i hn).edge 0 u p = H.attach i u p := by simp [outline]

theorem cross_eq (hn : 2 ≤ n) {k : Fin (n+1)} (hk : k ≠ 0) (hv : v ∈ UnitRange) :
    (outline H i hn).edge 0 u p = (outline H i hn).edge k v p ↔ Cyclic 0 k u v := by
  simp only [outline,ite_true,ite_eq_right hk]
  rw [crossing H i hn (run_range hk hv),(surround hk hv).1,(surround hk hv).2]
  constructor
  · rintro (⟨⟨h,hv⟩,hu⟩|⟨⟨h,hv⟩,hu⟩)
    · exact .inr (.inl ⟨h,hu,hv⟩)
    · exact .inr (.inr ⟨h,hu,hv⟩)
  · rintro (⟨h,_⟩|⟨h,hu,hv⟩|⟨h,hu,hv⟩)
    · exact (hk h.symm).elim
    · exact .inl ⟨⟨h,hv⟩,hu⟩
    · exact .inr ⟨⟨h,hv⟩,hu⟩

theorem outline_eq (hn : 2 ≤ n) (j k : Fin (n+1)) (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) :
    (outline H i hn).edge j u p = (outline H i hn).edge k v p ↔ Cyclic j k u v := by
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k
      have he : (0:Fin (n+1)) ≠ 0+1 := by
        intro h
        have hh := congrArg Fin.val h
        rw [Fin.val_add_one,Fin.val_zero] at hh
        simp [show n ≠ 0 by omega] at hh
      rw [bottom,bottom,attach_inj]
      simp [Cyclic,show (0:Fin (n+1)) ≠ 1 by simpa using he]
    · exact cross_eq H i hn hk hv
  by_cases hk : k = 0
  · subst k
    rw [eq_comm,cyclic_symm]
    exact cross_eq H i hn hj hu
  simp only [outline,ite_eq_right hj,ite_eq_right hk]
  rw [top_inj H i hn,run_eq hj hk hu hv]

def reindex {α : Type*} (hn : 2 ≤ n) (σ : α ≃ Fin (n+1)) : Rim (L H i) α where
  edge j := (outline H i hn).edge (σ j)
  cont j := (outline H i hn).cont (σ j)
  depth j := (outline H i hn).depth (σ j)
  on j := (outline H i hn).on (σ j)
  full := by
    intro P hp
    obtain ⟨j,u,hu,he⟩ := (outline H i hn).full P hp
    exact ⟨σ.symm j,u,hu,by rw [σ.apply_symm_apply]; exact he⟩

theorem endpoint_eq {μ : ℝ} {K : Fin (n+1) → Side} (A : Corners K μ)
    (σ : Equiv.Perm (Fin (n+1)))
    (hl : ∀ j, σ (A.left j) = σ j-1) (hr : ∀ j, σ (A.right j) = σ j+1)
    (j k : Fin (n+1)) :
    Cyclic (σ j) (σ k) u v ↔
    (j = k ∧ u = v) ∨ (A.endpoint j k u ∧ A.endpoint k j v) := by
  have h1 (j k) : σ k = σ j+1 ↔ k = A.right j := by
    rw [← hr,σ.injective.eq_iff]
  have h2 (j k) : σ k = σ j+1 ↔ j = A.left k := by
    rw [← σ.injective.eq_iff (a := j) (b := A.left k),hl,eq_sub_iff_add_eq,eq_comm]
  constructor
  · rintro (⟨he,he'⟩|⟨h,hu,hv⟩|⟨h,hu,hv⟩)
    · exact .inl ⟨σ.injective he,he'⟩
    · exact .inr ⟨.inr ⟨(h1 j k).mp h,hu⟩,.inl ⟨(h2 j k).mp h,hv⟩⟩
    · exact .inr ⟨.inl ⟨(h2 k j).mp h,hu⟩,.inr ⟨(h1 k j).mp h,hv⟩⟩
  · rintro (⟨rfl,rfl⟩|⟨ha,hb⟩)
    · exact .inl ⟨rfl,rfl⟩
    · rcases ha with ⟨ha,hu⟩|⟨ha,hu⟩ <;> rcases hb with ⟨hb,hv⟩|⟨hb,hv⟩
      · exact (A.distinct j (ha.symm.trans ((h1 j k).mp ((h2 j k).mpr hb)))).elim
      · exact .inr (.inr ⟨(h1 k j).mpr hb,hu,hv⟩)
      · exact .inr (.inl ⟨(h1 j k).mpr ha,hu,hv⟩)
      · exact (A.distinct j (((h2 k j).mp ((h1 k j).mpr hb)).symm.trans ha)).elim

end LeafRef
end
end SaddleShell
