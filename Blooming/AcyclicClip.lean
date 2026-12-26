import AcyclicBook
import DistributedSlots

noncomputable section
namespace TriangleTree.Clipping

variable {X A : Type} [MetricSpace X]

theorem moved_origin {V : Type} [NormedAddCommGroup V] (R : V → V)
    (h : Isometry R) (a b x : V) :
    dist (a + R (x-a)) (b + R (x-b)) ≤ 2 * dist a b := by
  refine (dist_triangle _ (a + R (x-b)) _).trans ?_
  rw [dist_add_left,dist_add_right,h.dist_eq,dist_sub_left]
  exact le_of_eq (two_mul _).symm

def applyPath (f : A → X → X) : List A → X → X
  | [], x => x
  | j::js, x => f j (applyPath f js x)

theorem accumulated (f g : A → X → X) (hf : ∀ j, Isometry (f j))
    (err : A → ℝ) (h : ∀ j x, dist (f j x) (g j x) ≤ err j)
    (js : List A) (x y : X) :
    dist (applyPath f js x) (applyPath g js y) ≤ (js.map err).sum + dist x y := by
  induction js with
  | nil => simp [applyPath]
  | cons j js ih =>
    simp only [applyPath,List.map_cons,List.sum_cons,add_assoc]
    refine (dist_triangle _ (f j (applyPath g js y)) _).trans ?_
    rw [(hf j).dist_eq,add_comm (err j)]
    exact add_le_add ih (h _ _)

section Block
variable {H : Type} [Monoid H]

def Action (R : H → X → X) := (∀ x, R 1 x = x) ∧
  ∀ p q x, R (p*q) x = R p (R q x)

omit [MetricSpace X] in
theorem collapse (R : H → X → X) (a : Action R) (angle : A → H)
    (js : List A) (x : X) :
    applyPath (fun j => R (angle j)) js x = R (js.map angle).prod x := by
  induction js with
  | nil => exact (a.1 x).symm
  | cons j js ih =>
    simp only [applyPath,List.map_cons,List.prod_cons,a.2,ih]
end Block

section Transfer
variable {Q S Y : Type} [TopologicalSpace Q] [TopologicalSpace S]
  [TopologicalSpace Y] [CompactSpace Q]

theorem transfer {Z : Type} [TopologicalSpace Z] (bad : Set Z)
    (closed : IsClosed bad) (read : Q → Z) (cont : Continuous read)
    (ref : Z → Y) (actual : Q × S → Y) (o : S)
    (matchAt : ∀ q, actual (q,o) = ref (read q))
    (limitAt : ∀ q, read q ∈ bad → ContinuousAt actual (q,o))
    (hit : Set Y) (force : ∀ z ∈ bad, ref z ∈ interior hit) :
    ∃ W : Set S, IsOpen W ∧ o ∈ W ∧
      ∀ s ∈ W, ∀ q, read q ∈ bad → actual (q,s) ∈ hit := by
  have compact := (closed.preimage cont).isCompact
  obtain ⟨U,W,_,hw,sub,base,tube⟩ := generalized_tube_lemma compact
    (isCompact_singleton (x := o))
    (isOpen_interior (s := actual ⁻¹' hit)) (by
      rintro ⟨q,s⟩ ⟨hq,hs⟩
      change s = o at hs
      subst s
      have h : actual (q,o) ∈ interior hit := by rw [matchAt]; exact force _ hq
      exact mem_interior_iff_mem_nhds.mpr
        ((limitAt q hq) (mem_interior_iff_mem_nhds.mp h)))
  exact ⟨W,hw,base rfl,fun s hs q hq =>
    (show (q,s) ∈ actual ⁻¹' hit from interior_subset (tube (show (q,s) ∈ U ×ˢ W from ⟨sub hq,hs⟩)))⟩
end Transfer

theorem size (N ordinary guards samples rim faces : ℕ)
    (ho : 2 * ordinary ≤ 5 * N) (hg : guards + 1 = N)
    (hs : samples = 4 * (ordinary + guards))
    (hr : rim = 2 * N + 6 + samples)
    (hf : faces = 2 * (rim - 2) + 2 * rim) :
    rim ≤ 16 * N + 2 ∧ faces ≤ 64 * N + 4 := by omega

open FreeNet FreeNet.Distributed
open FreeNet.Distributed.Twelve (Bits Rows padded selector marked)
open scoped Classical

variable {n : ℕ} (I : SingleCut.Instance n)

def nL := Fintype.card (L (FreeNet.Distributed.X (Bits I) (Rows I)))
def nR := Fintype.card (R (Y (Bits I) (Rows I)))

def occupied : ℕ := ∑ l, (used (padded I) (selector I) (marked I) l).card

theorem rows : 2 * occupied I + 90 ≤ 5 * (nL I + nR I) := by
  have h : occupied I ≤ ∑ _ : L (FreeNet.Distributed.X (Bits I) (Rows I)), (5 : ℕ) := by
    apply Finset.sum_le_sum
    exact fun l _ => used_card (padded I) (selector I) (marked I)
      (GuardPadding.occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I)) l
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  obtain ⟨a,b⟩ := Twelve.counts I
  unfold nL nR
  omega

def rimCount := 2 * (nL I + nR I) + 6 +
    4 * (occupied I + (nL I + nR I - 1))

def faceCount := 2 * (rimCount I - 2) + 2 * rimCount I

theorem table_size :
    faceCount I + 716 ≤ 64 * (nL I + nR I) ∧
    faceCount I ≤ 2560 * (Source.Wire.wiring I).length + 108852 := by
  have r := rows I
  have h := Twelve.linear I
  obtain ⟨a,b⟩ := Twelve.counts I
  unfold Twelve.budget at a b
  unfold faceCount rimCount nL nR
  unfold nL nR at r
  omega

#print axioms table_size

#print axioms transfer
#print axioms collapse
#print axioms accumulated
#print axioms size
end TriangleTree.Clipping
