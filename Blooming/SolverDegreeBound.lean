import SolverRealize
import SolverSize

namespace FiniteDrawing.FiniteZero
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec LeanCanny.Connectivity
open Signs

namespace Reciprocal
variable {ι : Type} {v : (ι → ℝ) → ℕ → ℝ}

private theorem unary_length (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact Data.size_empty
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

theorem term_degree (h : ∀ j, Degree 1 (fun z => v z j)) (p : Term) :
    ∃ d, 1 ≤ d ∧ 18*d ≤ p.toData.size + 10 ∧ Degree d (fun z => p.eval (v z)) := by
  induction p with
  | const x =>
    refine ⟨1,le_rfl,?_,(Degree.const _).raise (by decide)⟩
    cases x <;> simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_length] <;>
      omega
  | var j =>
    refine ⟨1,le_rfl,?_,h j⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega
  | add p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    refine ⟨max d e,by omega,?_,(g.raise (le_max_left ..)).add (k.raise (le_max_right ..))⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega
  | mul p q hp hq =>
    obtain ⟨d,a,b,g⟩ := hp
    obtain ⟨e,c,f,k⟩ := hq
    refine ⟨d+e,by omega,?_,g.mul k⟩
    simp only [Term.toData,Data.cons_size,Data.size_empty,unary_length]
    omega

theorem residual_degree {p : Term} {d : ℕ} (n : ℕ) (h : ∀ j, Degree 1 (fun z => v z j))
    (a : 1 ≤ d) (b : Degree d (fun z => p.eval (v z))) :
    Degree (4*d+2) (fun z => (residual p (.var n)).eval (v z)) := by
  have g := (b.mul (h n)).add ((Degree.const ((-1 : ℤ) : ℝ)).raise (Nat.zero_le _))
  have s := (b.mul b).add (((h n).mul (h n)).raise (by omega))
  exact ((g.mul g).mul s).raise (by omega)

theorem equation_degree (n : ℕ) (l : List Term)
    (h : ∀ j, Degree 1 (fun z => v z j)) {s : ℕ} (bound : weight l + 6*l.length ≤ s) :
    Degree (4*((s+4)/18)+2) (fun z => (equation n l).eval (v z)) := by
  induction l generalizing n with
  | nil => exact (Degree.const _).raise (Nat.zero_le _)
  | cons p l ih =>
    change p.toData.size + weight l + 6*(l.length+1) ≤ s at bound
    obtain ⟨d,a,b,g⟩ := term_degree h p
    exact ((residual_degree n h a g).raise (by omega)).add (ih (n+1) (by omega))

variable (n : ℕ) (f : Formula)
abbrev Index := Fin n ⊕ Fin (tests f).length
def unpack (z : Index n f → ℝ) : Lifted n f :=
  (fun i => z (.inl i),fun i => z (.inr i))

def limit : ℕ := 4*((f.toData.size+4)/18)+2

noncomputable def polynomial (z : Index n f → ℝ) :=
  (equation n (tests f)).eval (env n f (unpack n f z))

theorem env_degree (j : ℕ) :
    Degree 1 (fun z => env n f (unpack n f z) j) := by
  unfold env Formula.extend
  split
  · exact Degree.coord _
  split
  · exact Degree.coord _
  exact (Degree.const 0).raise (by decide)

theorem degree : Degree (limit f) (polynomial n f) :=
  equation_degree n (tests f) (v:=fun z => env n f (unpack n f z))
    (env_degree n f) (test_cost f).2.1

theorem unpack_cont : Continuous (unpack n f) := by
  unfold unpack
  exact (continuous_pi fun i => continuous_apply (Sum.inl i : Index n f)).prodMk
    (continuous_pi fun i => continuous_apply (Sum.inr i : Index n f))

theorem image : unpack n f '' {z | polynomial n f z = 0} = surface n f := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  intro hw
  exact ⟨Sum.elim w.1 w.2,hw,rfl⟩

theorem limit_le : limit f ≤ f.toData.size / 2 := by
  have := (test_cost f).2.2
  unfold limit
  omega

theorem formula_degree : Degree (f.toData.size / 2) (polynomial n f) :=
  (degree n f).raise (limit_le f)

theorem point_budget (q : PointQuery) :
    2 * Fintype.card (Index q.space.dimension q.space.formula) + 3 * limit q.space.formula ≤
      (Input.point q).encode.length := by
  have hc := test_cost q.space.formula
  have hs := (test_cost q.source).2.2
  have := (test_cost q.target).2.2
  simp only [Index,Fintype.card_sum,Fintype.card_fin,limit,Input.encode,Input.toData,
    Data.length_toBits,Data.cons_size,Data.size_empty,unary_length]
  omega

theorem degree_point (q : PointQuery) :
    Degree ((Input.point q).encode.length / 3)
      (polynomial q.space.dimension q.space.formula) :=
  (degree _ _).raise (by have := point_budget q; omega)

open Compile Complexity SaddleShell

theorem word_budget (x : Binary.File) (r : ContactPolicy) (s : Bool) :
    let d := (pointQuery x r s).space
    2 * Fintype.card (Index d.dimension d.formula) + 3 * limit d.formula ≤
      (compile r s (Binary.code x)).length := by
  rw [compile,FreeNet.Physical.Drawing.round_trip]
  exact point_budget _

theorem polynomial_budget (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      2 * Fintype.card (Index d.dimension d.formula) + 3 * limit d.formula ≤
        b (Binary.code x).length := by
  obtain ⟨b,h,v⟩ := polynomial_length r s
  exact ⟨b,h,fun x => (word_budget x r s).trans (v _)⟩

theorem degree_polynomial (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      Degree (b (Binary.code x).length) (polynomial d.dimension d.formula) := by
  obtain ⟨b,h,v⟩ := polynomial_budget r s
  refine ⟨b,h,fun x => ?_⟩
  dsimp only
  apply (degree _ _).raise
  have bound := v x
  dsimp only at bound
  omega

end Reciprocal

theorem reciprocal_degree (n : ℕ) (f : Formula) :
    ∃ P : ((Fin n ⊕ Fin (tests f).length) → ℝ) → ℝ, Degree (Reciprocal.limit f) P ∧
      (fun z => ((fun i => z (.inl i)),(fun i => z (.inr i)))) '' {z | P z = 0} =
        surface n f :=
  ⟨_,Reciprocal.degree n f,Reciprocal.image n f⟩

#print axioms reciprocal_degree
#print axioms Reciprocal.formula_degree
#print axioms Reciprocal.point_budget
#print axioms Reciprocal.polynomial_budget
#print axioms Reciprocal.degree_polynomial
end FiniteDrawing.FiniteZero
