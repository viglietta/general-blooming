import SolverWingWalk
import SolverWingLabel
import SolverWingCells

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Pattern
open scoped Classical
noncomputable section

def pattern {n : ℕ} {L R : Type} (le : 18 ≤ n+1) (f : Small n ≃ L)
    (g : Large n ≃ R) : Guards (Edge n) L R where
  l := f ∘ src le
  r := g ∘ dst
  ρ := (Fintype.card (Edge n) : ℝ)⁻¹
  p _ := (Fintype.card (Edge n) : ℝ)⁻¹
  floor _ := le_rfl
  pos := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  mass := by
    have p : (0:ℝ) < Fintype.card (Edge n) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ p.ne']
  d := 4*n+2
  length := by omega
  connected := Pattern.connected le f g

def thin {E L R : Type} [Fintype E] (G : Guards E L R) :=
  (∀ i, ∃ s : Finset R, s.card ≤ 3 ∧ ∀ e, G.l e = i → G.r e ∈ s) ∧
  (∀ j, ∃ s : Finset L, s.card ≤ 2 ∧ ∀ e, G.r e = j → G.l e ∈ s)

theorem pattern_thin {n : ℕ} {L R : Type} (le : 18 ≤ n+1) (f : Small n ≃ L)
    (g : Large n ≃ R) : thin (pattern le f g) := by
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := f.surjective i
    refine ⟨(cols i).image g,Finset.card_image_le.trans (size_cols i),?_⟩
    intro e eq
    have s : src le e = i := f.injective eq
    subst i
    exact Finset.mem_image.mpr ⟨_,(adjacency le e).1,rfl⟩
  · intro j
    obtain ⟨j,rfl⟩ := g.surjective j
    refine ⟨(rows le j).image f,Finset.card_image_le.trans (size_rows le j),?_⟩
    intro e eq
    have s : dst e = j := g.injective eq
    subst j
    exact Finset.mem_image.mpr ⟨_,(adjacency le e).2,rfl⟩

variable {k : ℕ} (I : SingleCut.Instance k)
abbrev links := 5*budget I + 46

theorem sparse : ∃ G : Guards (Edge (links I)) (A I) (B I),
    G.d = 4*links I + 2 ∧ G.ρ = (Fintype.card (Edge (links I)) : ℝ)⁻¹ ∧
    thin G ∧ (∀ e, vacant I (G.l e) (G.r e)) ∧
    Fintype.card (Edge (links I)) + 1 = Fintype.card (A I) + Fintype.card (B I) := by
  have a : Fintype.card (Small (links I)) = Fintype.card (A I) := by
    rw [(counts I).1,Fintype.card_fin]
  have b : Fintype.card (Large (links I)) = Fintype.card (B I) := by
    rw [(counts I).2,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  let f := Fintype.equivOfCardEq a
  let g := Fintype.equivOfCardEq b
  have le : 18 ≤ links I + 1 := by unfold links; omega
  obtain ⟨u,ok⟩ := label le (by unfold links; omega) f g
    (used (padded I) (selector I) (marked I))
    (GuardSlots.rightUsed (padded I) (selector I) (marked I))
    (by intros; simp [used,GuardSlots.rightUsed])
    (used_card _ _ _ (GuardPadding.occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I)))
    (GuardSlots.rightUsed_card _ _ _ (GuardPadding.unary (ForkTransfer.G I) _ _ (ForkTransfer.unary I)))
  refine ⟨pattern le u g,rfl,rfl,pattern_thin le u g,?_,by rw [Pattern.count,a,b]⟩
  intro e
  change vacant I (u (src le e)) (g (dst e))
  simpa [used,vacant] using ok e

#print axioms sparse
end
end TriangleTree.Comparisons
