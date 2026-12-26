import SolverBranchLocal

namespace FiniteDrawing.FiniteZero.Thom.Branch
open Filter Topology Set
open scoped Classical
noncomputable section

def Has (d : ℕ) (f : ℕ → ℝ) (s : Fin d → ℕ) :=
  ∃ x, value d f x = 0 ∧ signature d f x = s

def chooseRoot (d : ℕ) (f : ℕ → ℝ) (s : Fin d → ℕ) : ℝ :=
  if h : Has d f s then Classical.choose h else 0

variable {d : ℕ} {f : ℝ → ℕ → ℝ} {I : Set ℝ} {a x : ℝ} {s : Fin d → ℕ}

theorem Has.spec {F : ℕ → ℝ} (hs : Has d F s) :
    value d F (chooseRoot d F s) = 0 ∧ signature d F (chooseRoot d F s) = s := by
  rw [chooseRoot,dite_eq_left hs]
  exact Classical.choose_spec hs

theorem chooseRoot_eq {F : ℕ → ℝ} (lead : F d ≠ 0) (root : value d F x = 0)
    (sig : signature d F x = s) : chooseRoot d F s = x := by
  have h : Has d F s := ⟨x,root,sig⟩
  exact signature_injective (d:=d) (f:=F) ⟨d,le_rfl,lead⟩ h.spec.1 root (h.spec.2.trans sig.symm)

theorem Stable.around (h : Stable d f I) (ha : a ∈ I) (hs : Has d (f a) s) :
    ∀ᶠ t in 𝓝 a, Has d (f t) s := by
  obtain ⟨y,hy,eq⟩ := hs
  filter_upwards [h.hit ha hy Filter.univ_mem] with t hit
  obtain ⟨z,_,hz,hz'⟩ := hit
  exact ⟨z,hz,hz'.trans eq⟩

theorem Stable.continuous_at (h : Stable d f I) (ha : a ∈ I) (hs : Has d (f a) s) :
    ContinuousAt (fun t => chooseRoot d (f t) s) a := by
  apply tendsto_def.mpr
  intro U hu
  filter_upwards [h.op.mem_nhds ha,h.hit ha hs.spec.1 hu] with t ht hit
  obtain ⟨z,zu,hz,eq⟩ := hit
  change chooseRoot d (f t) s ∈ U
  rwa [chooseRoot_eq (h.lead _ ht) hz (eq.trans hs.spec.2)]

theorem Stable.local_branch (h : Stable d f I) (ha : a ∈ I) (root : value d (f a) x = 0) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ x ∈ V ∧ U ⊆ I ∧
      ∃ β : ℝ → ℝ, ContinuousOn β U ∧ β a = x ∧ ∀ t ∈ U, β t ∈ V ∧
        value d (f t) (β t) = 0 ∧ signature d (f t) (β t) = signature d (f a) x ∧
        ∀ y ∈ V, value d (f t) y = 0 → y = β t := by
  let s := signature d (f a) x
  let β (t : ℝ) := chooseRoot d (f t) s
  have hs : Has d (f a) s := ⟨x,root,rfl⟩
  have eq : β a = x := chooseRoot_eq (h.lead a ha) root rfl
  obtain ⟨A,na,B,nb,ok⟩ := mem_nhds_prod_iff.mp (h.keep_signature ha x)
  obtain ⟨V,bsub,opV,xv⟩ := mem_nhds_iff.mp nb
  have near : ∀ᶠ t in 𝓝 a, t ∈ I ∧ t ∈ A ∧ Has d (f t) s ∧ β t ∈ V :=
    (show ∀ᶠ t in 𝓝 a, t ∈ I from h.op.mem_nhds ha).and
      ((show ∀ᶠ t in 𝓝 a, t ∈ A from na).and ((h.around ha hs).and
        ((h.continuous_at ha hs).eventually (opV.mem_nhds (show β a ∈ V from eq.symm ▸ xv)))))
  obtain ⟨U,sub,opU,au⟩ := mem_nhds_iff.mp near
  refine ⟨U,V,opU,opV,au,xv,fun _ ht => (sub ht).1,β,?_,eq,?_⟩
  · exact fun _ ht => (h.continuous_at (sub ht).1 (sub ht).2.2.1).continuousWithinAt
  intro t ht
  obtain ⟨ti,ta,hit,tv⟩ := sub ht
  refine ⟨tv,hit.spec.1,hit.spec.2,?_⟩
  intro y yv zy
  have sig := ok (show (t,y) ∈ A ×ˢ B from ⟨ta,bsub yv⟩) zy
  exact (chooseRoot_eq (h.lead _ ti) zy sig).symm

#print axioms Stable.local_branch
end
end FiniteDrawing.FiniteZero.Thom.Branch
