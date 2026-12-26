import SolverFew

namespace FiniteDrawing.Signs
open Set

variable {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
  {S A B : Set X} {p : X → Y} {z : Y}

omit [TopologicalSpace X] in
theorem slice_closure (h : z ∈ closure (p '' A)) {r : ℝ} (hr : 0 < r)
    (a : A ⊆ S) : z ∈ closure (p '' (A ∩ (S ∩ p ⁻¹' Metric.closedBall z r))) := by
  rw [Metric.mem_closure_iff] at h ⊢
  intro ε hε
  obtain ⟨_,⟨x,hx,rfl⟩,d⟩ := h (min ε r) (lt_min hε hr)
  refine ⟨p x,⟨x,⟨hx,a hx,?_⟩,rfl⟩,lt_of_lt_of_le d (min_le_left _ _)⟩
  rw [mem_preimage,Metric.mem_closedBall,dist_comm]
  exact d.le.trans (min_le_right _ _)

theorem select_piece (h : z ∈ closure (p '' (A ∩ B))) (small : Few B) :
    ∃ x ∈ A ∩ B, z ∈ closure (p '' (A ∩ pathComponentIn B x)) := by
  obtain ⟨t,ft,_,g⟩ := small
  have hsub : p '' (A ∩ B) ⊆ ⋃ x ∈ t, p '' (A ∩ pathComponentIn B x) := by
    rintro _ ⟨y,⟨hy,by'⟩,rfl⟩
    obtain ⟨x,hx,j⟩ := g y by'
    exact mem_iUnion₂.mpr ⟨x,hx,y,⟨hy,j⟩,rfl⟩
  have hz := closure_mono hsub h
  rw [ft.closure_biUnion] at hz
  obtain ⟨x,_,e⟩ := mem_iUnion₂.mp hz
  obtain ⟨_,⟨w,⟨hw,hj⟩,rfl⟩,_⟩ := Metric.mem_closure_iff.mp e 1 one_pos
  refine ⟨w,⟨hw,pathComponentIn_subset hj⟩,?_⟩
  rwa [pathComponentIn_congr hj]

def sectionAt (S : Set X) (p : X → Y) (z : Y) (r : ℝ) := S ∩ p ⁻¹' Metric.closedBall z r

theorem shrinking_chain (h : z ∈ closure (p '' A)) (a : A ⊆ S) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (small : ∀ i, Few (sectionAt S p z (r i))) :
    ∃ x : ℕ → X, (∀ i, x i ∈ A) ∧
      ∀ i, JoinedIn (sectionAt S p z (r i)) (x i) (x (i+1)) := by
  classical
  let Q := fun i => sectionAt S p z (r i)
  let T (i : ℕ) := {x // x ∈ A ∩ Q i ∧ z ∈ closure (p '' (A ∩ pathComponentIn (Q i) x))}
  obtain ⟨x,hx,ex⟩ := select_piece (slice_closure h (hr 0) a) (small 0)
  have next (i : ℕ) (u : T i) : ∃ v : T (i+1), JoinedIn (Q i) u.val v.val := by
    have za := slice_closure u.property.2 (hr (i+1)) (inter_subset_left.trans a)
    obtain ⟨v,⟨⟨va,vu⟩,vb⟩,hv⟩ := select_piece za (small (i+1))
    have vz : z ∈ closure (p '' (A ∩ pathComponentIn (Q (i+1)) v)) :=
      by
        refine closure_mono (image_mono ?_) hv
        exact fun _ t => ⟨t.1.1,t.2⟩
    exact ⟨⟨v,⟨va,vb⟩,vz⟩,vu⟩
  let v : ∀ i, T i := Nat.rec (motive:=T) ⟨x,hx,ex⟩ (fun i t => (next i t).choose)
  exact ⟨fun i => (v i).val,fun i => (v i).property.1.1,
    fun i => (next i (v i)).choose_spec⟩

#print axioms shrinking_chain
end FiniteDrawing.Signs
