import CannyProblem

namespace FiniteDrawing.Signs
variable {X : Type} [TopologicalSpace X] {S : Set X} {x y : X} {p u : X → ℝ}

theorem same_sign_on (a : ContinuousOn p S) (b : ContinuousOn u S)
    (h : ∀ z ∈ S, u z = (p z)⁻¹) (c : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) :
    (p x = 0 ↔ p y = 0) ∧ (p x < 0 ↔ p y < 0) := by
  have zero {i j : X} (hi : i ∈ S) (hj : j ∈ S) (e : p i = 0) : p j = 0 := by
    by_contra ne
    obtain ⟨r,l,t⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    have q : r ∈ Set.Icc (p i * u i) (p j * u j) := by
      rw [e,zero_mul,h j hj,mul_inv_cancel₀ ne]
      exact ⟨l.le,t.le⟩
    obtain ⟨z,hz,v⟩ := c.intermediate_value hi hj (a.mul b) q
    change p z * u z = r at v
    by_cases m : p z = 0
    · rw [m,zero_mul] at v
      exact l.ne v
    · rw [h z hz,mul_inv_cancel₀ m] at v
      exact t.ne v.symm
  have neg {i j : X} (hi : i ∈ S) (hj : j ∈ S) (e : p i < 0) : p j < 0 := by
    by_contra ne
    obtain ⟨z,hz,v⟩ := c.intermediate_value hi hj a ⟨e.le,le_of_not_gt ne⟩
    exact e.ne (zero hz hi v)
  exact ⟨⟨zero hx hy,zero hy hx⟩,⟨neg hx hy,neg hy hx⟩⟩

theorem same_sign (a : Continuous p) (b : Continuous u)
    (h : ∀ z ∈ S, u z = (p z)⁻¹) (c : JoinedIn S x y) :
    (p x = 0 ↔ p y = 0) ∧ (p x < 0 ↔ p y < 0) :=
  same_sign_on a.continuousOn b.continuousOn (fun z hz => h z (pathComponentIn_subset hz))
    (isPathConnected_pathComponentIn c.source_mem).isConnected.isPreconnected
    (mem_pathComponentIn_self c.source_mem) c

#print axioms same_sign_on
#print axioms same_sign
end FiniteDrawing.Signs
