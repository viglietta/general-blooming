import SolverBranchGlobal
import SolverThomRead

namespace FiniteDrawing.FiniteZero.Thom.Branch
open Set
open scoped Classical
noncomputable section

variable {d : ℕ} {f : ℝ → ℕ → ℝ} {I : Set ℝ} {a t x : ℝ}

theorem Stable.occupied_iff (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (ht : t ∈ I) (m i : ℕ) :
    occupied d (f a) m i ↔ occupied d (f t) m i := by
  have move (p q : ℝ) (hp : p ∈ I) (hq : q ∈ I) :
      occupied d (f p) m i → occupied d (f q) m i := by
    rintro ⟨y,root,eq⟩
    obtain ⟨z,hz,same⟩ := h.persist conn hp (s:=signature d (f p) y) ⟨y,root,rfl⟩ q hq
    exact ⟨z,hz,by rwa [label,same]⟩
  exact ⟨move a t ha ht,move t a ht ha⟩

theorem Stable.count_eq (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (ht : t ∈ I) (m : ℕ) : count d (f a) m = count d (f t) m := by
  rw [count_sum,count_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact if_congr (h.occupied_iff conn ha ht m i) rfl rfl

theorem Stable.modulus_eq (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (ht : t ∈ I) : modulus d (f a) = modulus d (f t) := by
  have e : count d (f a) = count d (f t) := funext (h.count_eq conn ha ht)
  unfold modulus
  rw [e]

theorem Stable.transport_read (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (root : value d (f a) x = 0) (ht : t ∈ I) :
    rootAt d (f t) (label d (f a) (modulus d (f a)) x) = transport d f a x t := by
  obtain ⟨eq,sig⟩ := (h.global_branch conn ha root).2.2 t ht
  apply rootAt_eq (f:=f t) ⟨d,le_rfl,h.lead t ht⟩ eq
  rw [label,label,h.modulus_eq conn ha ht,sig]

theorem Stable.read_continuous (h : Stable d f I) (conn : IsPreconnected I) (i : ℕ) :
    ContinuousOn (fun t => rootAt d (f t) i) I := by
  by_cases live : ∃ a ∈ I, occupied d (f a) (modulus d (f a)) i
  · obtain ⟨a,ha,y,root,rfl⟩ := live
    exact (h.global_branch conn ha root).1.congr fun _ ht =>
      h.transport_read conn ha root ht
  push Not at live
  apply (continuousOn_const (c := (0 : ℝ))).congr
  intro t ht
  exact dite_eq_right (live t ht)

#print axioms Stable.modulus_eq
#print axioms Stable.read_continuous
end
end FiniteDrawing.FiniteZero.Thom.Branch
