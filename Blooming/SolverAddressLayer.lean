import SolverAddressExpand
import SolverZeroAccess

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
noncomputable section

theorem finite_height {E : Type} [TopologicalSpace E] {S : Set E} {u : E → ℝ}
    {a : ℝ} {x : E} (cont : ContinuousOn u S) (finite : (u '' S).Finite)
    (hx : x ∈ S) (ha : u x = a) :
    connectedComponentIn S x ⊆ {y | u y = a} := by
  intro y hy
  let C := connectedComponentIn S x
  have conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have sub : C ⊆ S := connectedComponentIn_subset _ _
  have start : x ∈ C := mem_connectedComponentIn hx
  have no (z w : E) (hz : z ∈ C) (hw : w ∈ C) (lt : u z < u w) : False := by
    apply Ioo_infinite lt
    apply finite.subset
    intro t ht
    obtain ⟨v,hv,e⟩ := conn.intermediate_value hz hw (cont.mono sub)
      (show t ∈ Icc (u z) (u w) from ⟨ht.1.le,ht.2.le⟩)
    exact ⟨v,sub hv,e⟩
  exact (le_antisymm (le_of_not_gt (no x y start hy)) (le_of_not_gt (no y x hy start))).trans ha

variable {r : Query} {a : ℝ} {x y : Fin r.n → ℝ}

theorem cut_join (hx : x ∈ sliceSet r a) :
    y ∈ connectedComponentIn (sliceSet r a) x ↔ JoinedIn (sliceSet r a) x y := by
  have spec : sliceSet r a = {z | sliceCost r.n r.P r.h a z = 0} :=
    (slice_zero _ _ _ _).symm
  constructor
  · intro h
    rw [spec] at h hx ⊢
    rw [connectedComponentIn_eq_image hx] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact (zero_join (slice_degree _ _ _ _) ⟨x,hx⟩ v).mp hv
  · intro p
    exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
      |>.subset_connectedComponentIn (mem_pathComponentIn_self hx) pathComponentIn_subset p

def layer (r : Query) (p : Poly) :=
  {z | z ∈ surface r ∧ p.eval (altitude r z) = 0}

theorem layer_path (p : Poly) (nz : p ≠ 0) (root : p.eval a = 0)
    (hx : x ∈ sliceSet r a) :
    y ∈ connectedComponentIn (sliceSet r a) x ↔ JoinedIn (layer r p) x y := by
  have sub : sliceSet r a ⊆ layer r p :=
    fun _ h => ⟨h.1,by rw [h.2,root]⟩
  have fin : (altitude r '' layer r p).Finite :=
    (Band.roots nz).1.subset (by rintro _ ⟨z,hz,rfl⟩; exact hz.2)
  have cont : ContinuousOn (altitude r) (layer r p) :=
    (SectionTerms.degree r.n r.h).continuous.continuousOn
  constructor
  · exact fun h => ((cut_join hx).mp h).mono sub
  · intro joined
    have full : y ∈ connectedComponentIn (layer r p) x :=
      (isPathConnected_pathComponentIn (sub hx)).isConnected.isPreconnected
        |>.subset_connectedComponentIn (mem_pathComponentIn_self (sub hx)) pathComponentIn_subset joined
    have same := finite_height cont fin (sub hx) hx.2
    have narrow : connectedComponentIn (layer r p) x ⊆ sliceSet r a :=
      fun _ h => ⟨(connectedComponentIn_subset _ _ h).1,same h⟩
    have conn : IsPreconnected (connectedComponentIn (layer r p) x) :=
      isPreconnected_connectedComponentIn
    exact conn.subset_connectedComponentIn (mem_connectedComponentIn (sub hx)) narrow full

#print axioms cut_join
#print axioms layer_path
end
end Bridge.Workspace.Param.Address
