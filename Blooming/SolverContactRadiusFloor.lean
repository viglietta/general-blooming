import SolverContactRadiusBits
import SolverSectionCuts
import SolverZeroAccess
import SolverCoercive

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace LeanCanny.ETR Set Filter Topology
open SectionTerms (onVector locus)
open Bridge.Emit (ones)
open Boundary.Syntax (total total_eval)
noncomputable section

def radial (n : ℕ) := total (fun i => BoxSyntax.square (.var i)) n

theorem radial_eq (n : ℕ) : onVector n (radial n) = penalty 0 := by
  funext z
  rw [onVector,radial,total_eval,← Fin.sum_univ_eq_sum_range,penalty]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [BoxSyntax.square_eval,Term.eval,Formula.extend]

theorem radial_space {X : Type} {s : X → Word} {n : X → ℕ}
    (hn : Space s (fun x => ones (n x))) :
    Space s (fun x => (radial (n x)).toData.toBits) := by
  apply Boundary.Syntax.total_space (f:=fun _ i => BoxSyntax.square (.var i)) hn
  intro Y u x i ctx hi
  exact BoxSyntax.square_space hi.variableTerm

variable {n : ℕ} {P : Term} {x : Fin n → ℝ} {r : ℝ}

def NoMin (n : ℕ) (P : Term) (r : ℝ) :=
  ∀ z ∈ locus n P, r ≤ penalty 0 z →
    ¬(∀ᶠ w in 𝓝[locus n P] z, penalty 0 z ≤ penalty 0 w)

def part (n : ℕ) (P : Term) (x : Fin n → ℝ) := pathComponentIn (locus n P) x

theorem part_open (n : ℕ) (P : Term) (x : Fin n → ℝ) :
    ∃ U, IsOpen U ∧ part n P x = locus n P ∩ U := by
  refine ⟨(locus n P \ part n P x)ᶜ,
    (zero_path_diff_closed (SectionTerms.degree n P) x).isOpen_compl,?_⟩
  ext y
  exact ⟨fun hy => ⟨pathComponentIn_subset hy,fun e => e.2 hy⟩,
    fun h => by_contra fun e => h.2 ⟨h.1,e⟩⟩

theorem NoMin.tail (h : NoMin n P r) (hx : x ∈ locus n P) :
    Tail (part n P x) (penalty 0) r := by
  obtain ⟨U,op,region⟩ := part_open n P x
  have lower (z) (hz : z ∈ part n P x) (high : r ≤ penalty 0 z)
      (V) (vo : IsOpen V) (mem : z ∈ V) :
      ∃ y ∈ part n P x, y ∈ V ∧ penalty 0 y < penalty 0 z := by
    rw [region] at hz ⊢
    obtain ⟨y,hy,⟨hU,hV⟩,lt⟩ :=
      lower_of_no_min h z hz.1 high _ (op.inter vo) ⟨hz.2,mem⟩
    exact ⟨y,⟨hy,hU⟩,hV,lt⟩
  have cl : IsClosed (part n P x) := zero_path_closed (SectionTerms.degree n P) x
  refine ⟨?_,fun t _ => (penalty_compact 0 t).inter_left cl,penalty_cont 0,lower⟩
  obtain ⟨z,hz,least⟩ := penalty_min 0 cl ⟨x,mem_pathComponentIn_self hx⟩
  refine ⟨z,hz,show penalty 0 z ≤ r from le_of_not_gt ?_⟩
  intro large
  obtain ⟨y,hy,_,lt⟩ := lower _ hz large.le univ isOpen_univ (mem_univ _)
  exact lt.not_ge (least y hy)

theorem NoMin.increase {t : ℝ} (h : NoMin n P r) (le : r ≤ t) : NoMin n P t :=
  fun x hx big => h x hx (le.trans big)

theorem no_min {M d : ℕ} {c : ℕ → ℤ}
    (nz : ∃ i < (M+1)^(n+2), c i ≠ 0)
    (van : BoxBoundary.Vanishes
      (BoxBoundary.region (locus n P) (onVector n (radial n))) M c)
    (bound : ∀ i < (M+1)^(n+2), (c i).natAbs < 2^d) :
    NoMin n P (2^(firstBits d)) := by
  rw [radial_eq] at van
  have ok := BoxBoundary.law (BoxBoundary.realizes_region _ _) van
  obtain ⟨a,ha,live⟩ := BoxBoundary.rows_nonzero nz
  have cost (j) (hj : j ≤ M) : (BoxBoundary.rows n M c a j).natAbs ≤ 2^d := by
    have lt : j*(M+1)^(n+1)+a < (M+1)^(n+2) := by
      rw [pow_succ' (M+1) (n+1)]
      exact lt_of_lt_of_le (Nat.add_lt_add_left ha _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
    exact (bound _ lt).le
  intro z hz high low
  have large : ((2^d : ℕ) : ℝ)+1 < penalty 0 z := by
    apply lt_of_lt_of_le _ high
    exact_mod_cast room d
  exact large_ne live cost large (ok.local_equation hz (.inl low) a ha)

theorem floor_space {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    ∃ d : X → ℕ, Short s d ∧ ∀ x, NoMin (n x) (P x) (2^(firstBits (d x))) := by
  obtain ⟨M,c,hM,hc,ok⟩ := SectionTerms.ordinary hn hp (radial_space hn)
  obtain ⟨d,hd,h⟩ := IntFamily.width hc (hM.succ.radixPow hn.unarySucc.unarySucc)
  exact ⟨d,hd,fun x => no_min (ok x).1 (ok x).2 (h x)⟩

#print axioms floor_space
#print axioms NoMin.tail
end
end FiniteDrawing.FiniteZero.ContactRadius
