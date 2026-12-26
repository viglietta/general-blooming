import SphereLiftOcta

noncomputable section
namespace SurfaceExact

variable {X ι : Type} [TopologicalSpace X]

theorem sphere_bits (sph : Disk.Sphere ≃ₜ X) (U : ι → Set X) (bits : ι → ι → Bool)
    (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (triple : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → (bits i j ^^ bits j k) = bits i k) :
    ∃ b : ι → X → Bool, (∀ i z, IsOpen {x | x ∈ U i ∧ b i x = z}) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → (b i x ^^ b j x) = bits i j := by
  let C : BitCover X ι := ⟨U,bits,op,cover,triple⟩
  let f := BitCover.radialHomeo.symm.trans sph
  have h := C.has_comp (C.has_octa f.continuous) f.symm.continuous
  rw [show f ∘ f.symm = id from funext f.apply_symm_apply] at h
  exact h

theorem sphere_colors (sph : Disk.Sphere ≃ₜ X) (U : ι → Set X) (bits : ι → ι → Bool)
    (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (triple : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → (bits i j ^^ bits j k) = bits i k)
    (conn : ∀ i, IsPreconnected (U i)) :
    ∃ b : ι → Bool, ∀ i j x, x ∈ U i → x ∈ U j → (b i ^^ b j) = bits i j := by
  obtain ⟨b,ob,pair⟩ := sphere_bits sph U bits op cover triple
  have constant (i : ι) : ∃ z : Bool, ∀ x ∈ U i, b i x = z := by
    by_cases h : ∃ x ∈ U i, b i x = false
    · let A := {x | x ∈ U i ∧ b i x = false}
      let B := {x | x ∈ U i ∧ b i x = true}
      have dis : Disjoint A B := Set.disjoint_left.mpr
        (fun x hx hy => Bool.false_ne_true (hx.2.symm.trans hy.2))
      have sub : U i ⊆ A ∪ B := by
        intro x hx
        cases e : b i x
        · exact Or.inl ⟨hx,e⟩
        · exact Or.inr ⟨hx,e⟩
      obtain ⟨y,hy,hf⟩ := h
      have s := (conn i).subset_left_of_subset_union (ob i false) (ob i true)
        dis sub ⟨y,hy,hy,hf⟩
      exact ⟨false,fun _ hx => (s hx).2⟩
    · refine ⟨true,?_⟩
      intro x hx
      cases e : b i x
      · exact (h ⟨x,hx,e⟩).elim
      · rfl
  choose z hz using constant
  refine ⟨z,?_⟩
  intro i j x hi hj
  rw [← hz i x hi,← hz j x hj]
  exact pair i j x hi hj

end SurfaceExact
