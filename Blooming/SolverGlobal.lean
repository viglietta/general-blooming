import SolverBoxed
import SolverCompact
import SolverFew

namespace FiniteDrawing.FiniteZero
open FiniteDrawing.Signs Set

variable (join : ∀ {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ},
  Degree d P → IsCompact {x | P x = 0} → ∀ x y : {x | P x = 0},
    y ∈ connectedComponent x → JoinedIn {x | P x = 0} x.val y.val)
  {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}
include join

theorem global_bound {A : Type} [Fintype A] (hp : Degree d P)
    (x : A → {x | P x = 0}) (sep : ∀ i j, i ≠ j → ¬JoinedIn {x | P x = 0} (x i).val (x j).val) :
    Fintype.card A ≤ (2*(2*d+4)+1)^Fintype.card (ι ⊕ ι) := by
  classical
  let c : ι → ℝ := fun _ => 0
  let r := (∑ i, Dist.dist (x i).val c) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => dist_nonneg) zero_lt_one
  have inside (i : A) : (x i).val ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    exact le_trans (Finset.single_le_sum (f:=fun j => Dist.dist (x j).val c)
      (fun _ _ => dist_nonneg) (Finset.mem_univ i)) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨F,hf,pos,comp,proj⟩ := boxed hp c hr
  have pre (i : A) : ∃ y : {y | F y = 0}, Box.project y.val = (x i).val := by
    have e : (x i).val ∈ {x | P x = 0} ∩ Metric.closedBall c r := ⟨(x i).property,inside i⟩
    rw [← proj] at e
    obtain ⟨y,hy,h⟩ := e
    exact ⟨⟨y,hy⟩,h⟩
  choose y hy using pre
  apply compact_bound hf hf.continuous pos comp y
  intro i j ne same
  have cont : Continuous (Box.project (ι:=ι)) :=
    continuous_pi (fun i => continuous_apply (Sum.inl i : ι ⊕ ι))
  have path := (join hf comp (y i) (y j) same).map cont.continuousOn
  change Box.project '' {x | F x = 0} = _ at proj
  rw [proj,hy,hy] at path
  exact sep i j ne (path.mono inter_subset_left)

theorem few_bound_of_join (hp : Degree d P) :
    ∃ t : Set (ι → ℝ), t.Finite ∧ t.ncard ≤ (2*(2*d+4)+1)^Fintype.card (ι ⊕ ι) ∧
      t ⊆ {x | P x = 0} ∧ ∀ a ∈ {x | P x = 0}, ∃ x ∈ t, JoinedIn {x | P x = 0} x a := by
  classical
  let K := {x | P x = 0}
  let N := (2*(2*d+4)+1)^Fintype.card (ι ⊕ ι)
  let U := Set.range (fun x : K => pathComponentIn K x.val)
  have rep (u : U) : ∃ x : K, pathComponentIn K x.val = u.val := u.property
  choose r hr using rep
  have bound {A : Type} [Fintype A] (g : A → U) (inj : Function.Injective g) :
      Fintype.card A ≤ N := by
    apply global_bound join hp (fun i => r (g i))
    intro i j ne h
    have e : pathComponentIn K (r (g i)).val = pathComponentIn K (r (g j)).val :=
      pathComponentIn_congr h.symm
    rw [hr,hr] at e
    exact ne (inj (Subtype.ext e))
  have fin : U.Finite := by
    by_contra h
    let g := Set.Infinite.natEmbedding U h
    have b := bound (fun i : Fin (N+1) => g i.val)
      (fun _ _ e => Fin.ext (g.injective e))
    rw [Fintype.card_fin] at b
    exact Nat.not_succ_le_self N b
  let := fin.fintype
  let pick := fun u : U => (r u).val
  have inj : Function.Injective pick := by
    intro u v e
    change (r u).val = (r v).val at e
    apply Subtype.ext
    rw [← hr,← hr,e]
  refine ⟨Set.range pick,Set.finite_range _,?_,?_,?_⟩
  · rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
    exact bound id Function.injective_id
  · rintro _ ⟨u,rfl⟩
    exact (r u).property
  · intro a ha
    let u : U := ⟨pathComponentIn K a,⟨⟨a,ha⟩,rfl⟩⟩
    refine ⟨pick u,Set.mem_range_self u,?_⟩
    change a ∈ pathComponentIn K (r u).val
    rw [hr]
    exact mem_pathComponentIn_self ha

theorem few_of_join (hp : PolynomialFn P) : Few {x | P x = 0} := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨t,fin,_,sub,cov⟩ := few_bound_of_join join h
  exact ⟨t,fin,sub,cov⟩

#print axioms global_bound
#print axioms few_bound_of_join
#print axioms few_of_join
end FiniteDrawing.FiniteZero
