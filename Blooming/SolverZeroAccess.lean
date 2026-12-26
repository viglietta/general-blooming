import SolverFinite
import SolverAccess

namespace FiniteDrawing.FiniteZero
open Signs Set

variable {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}

theorem zero_section_few (hp : Degree d P) (y : ι → ℝ) (r : ℝ) (hr : 0 < r) :
    Few ({z | P z = 0} ∩ Metric.closedBall y r) := by
  obtain ⟨F,hf,_,_,image⟩ := boxed hp y hr
  rw [← image]
  exact (polynomial_few ⟨_,hf⟩).image
    (continuous_pi fun i => continuous_apply (Sum.inl i : ι ⊕ ι)).continuousOn

theorem zero_path_closed (hp : Degree d P) (x : ι → ℝ) :
    IsClosed (pathComponentIn {z | P z = 0} x) := by
  let S := {z | P z = 0}
  have cl : IsClosed S := isClosed_eq hp.continuous continuous_const
  apply isClosed_of_closure_subset
  intro y hy
  have mem : y ∈ S := closure_minimal pathComponentIn_subset cl hy
  have h : y ∈ closure (id '' pathComponentIn S x) := by rwa [image_id]
  have a := access continuous_id (fun r hr => zero_section_few hp y r hr) h
  rw [image_id] at a
  exact a.mono (insert_subset mem pathComponentIn_subset)

theorem zero_path_diff_closed (hp : Degree d P) (x : ι → ℝ) :
    IsClosed ({z | P z = 0} \ pathComponentIn {z | P z = 0} x) := by
  let S := {z | P z = 0}
  obtain ⟨t,fin,_,cover⟩ := polynomial_few ⟨_,hp⟩
  let J := {a | a ∈ t ∧ a ∉ pathComponentIn S x}
  have jf : J.Finite := fin.subset (fun _ h => h.1)
  let := jf.fintype
  have e : S \ pathComponentIn S x = ⋃ a : J, pathComponentIn S a.val := by
    ext y
    constructor
    · rintro ⟨hy,no⟩
      obtain ⟨a,ha,p⟩ := cover y hy
      exact mem_iUnion.mpr ⟨⟨a,ha,fun b => no (b.trans p)⟩,p⟩
    · intro h
      obtain ⟨a,p⟩ := mem_iUnion.mp h
      exact ⟨p.target_mem,fun b => a.property.2 (b.trans p.symm)⟩
  rw [e]
  exact isClosed_iUnion_of_finite (fun a => zero_path_closed hp a.val)

theorem zero_path_open (hp : Degree d P) (x : ι → ℝ) :
    IsOpen {y : {z | P z = 0} | y.val ∈ pathComponentIn {z | P z = 0} x} := by
  let S := {z | P z = 0}
  have e : {y : S | y.val ∈ pathComponentIn S x}ᶜ =
      (Subtype.val : S → _) ⁻¹' (S \ pathComponentIn S x) := by
    ext y
    exact (and_iff_right y.property).symm
  rw [← isClosed_compl_iff,e]
  exact (zero_path_diff_closed hp x).preimage continuous_subtypeVal

theorem zero_join (hp : Degree d P) (x y : {z | P z = 0}) :
    y ∈ connectedComponent x ↔ JoinedIn {z | P z = 0} x.val y.val := by
  have cl : IsClopen {u : {z | P z = 0} | u.val ∈ pathComponentIn {z | P z = 0} x.val} :=
    ⟨(zero_path_closed hp x.val).preimage continuous_subtypeVal,zero_path_open hp x.val⟩
  exact ⟨fun h => cl.connectedComponent_subset (x:=x) (mem_pathComponentIn_self x.property) h,
    fun p => pathComponent_subset_component x p.joined_subtype⟩

#print axioms zero_path_closed
#print axioms zero_path_diff_closed
#print axioms zero_path_open
#print axioms zero_join
end FiniteDrawing.FiniteZero
