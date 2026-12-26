import SolverContactRadiusFloor

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace LeanCanny.ETR Set Filter Topology
open SectionTerms (locus onVector)
open FiniteDrawing.FiniteZero.Sweep (Regular fiber LocalMinimum)
open Bridge.Emit (ones)
noncomputable section

variable {n : ℕ} {P : Term} {r s : ℝ}

def Safe (n : ℕ) (P : Term) (r : ℝ) :=
  ∀ u, Regular (cut (locus n P) (penalty 0) u) (penalty 0) (Ioo r u)

theorem cap_fiber {X : Type} {K : Set X} {t : X → ℝ} {a u : ℝ}
    (h : a ≤ u) : fiber (cut K t u) t a = fiber K t a := by
  ext x
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,show t x ≤ u from e.2.le.trans h⟩,e.2⟩⟩

theorem safe_of
    (no : Sweep.NoExtrema (locus n P) (penalty 0) (Ioi r))
    (gap : ∀ a > r, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, ∀ v, 0 < v → v < δ →
      ¬LocalMinimum (fiber (locus n P) (penalty 0) b) Sweep.cost v) :
    Safe n P r := by
  intro u
  have c : IsCompact (cut (locus n P) (penalty 0) u) :=
    (penalty_compact 0 u).inter_left
      (isClosed_eq (SectionTerms.degree n P).continuous continuous_const)
  have op := (Sweep.polynomial_local (SectionTerms.degree n P)).openFibers
    (penalty_cont 0).continuousOn no
  refine ⟨c,(penalty_cont 0).continuousOn,isOpen_Ioo,?_,?_⟩
  · intro a ha x hx d pos
    rw [cap_fiber ha.2.le] at hx
    filter_upwards [op a ha.1 x hx d pos,gt_mem_nhds ha.2] with b hb h
    rw [cap_fiber h.le]
    exact hb
  · apply Sweep.gap_of_minima c (penalty_cont 0).continuousOn (Sweep.cost_cont n)
      (by simp [Sweep.cost]) Sweep.cost_pos
    intro a ha
    obtain ⟨δ,pos,good⟩ := gap a ha.1
    refine ⟨δ,pos,?_⟩
    filter_upwards [good,gt_mem_nhds ha.2] with b hb h
    rw [cap_fiber h.le]
    exact hb

private theorem room_at {d : ℕ} (le : (2^(firstBits d) : ℝ) ≤ r) (lt : r < s) :
    ((2^d : ℕ) : ℝ)+1 < s := by
  apply lt_trans _ (lt_of_le_of_lt le lt)
  exact_mod_cast room d

private theorem digit {k M i j : ℕ} (hi : i < (M+1)^(k+1)) (hj : j ≤ M) :
    j*(M+1)^(k+1)+i < (M+1)^(k+2) := by
  rw [pow_succ' (M+1) (k+1)]
  exact lt_of_lt_of_le (Nat.add_lt_add_left hi _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))

theorem safe {L M d h : ℕ} {p c : ℕ → ℤ}
    (a : ∃ i < (L+1)^(n+2), p i ≠ 0)
    (b : ∃ i < (M+1)^(n+n+3), c i ≠ 0)
    (vp : BoxBoundary.Vanishes
      (BoxBoundary.region (locus n P) (onVector n (radial n))) L p)
    (vc : BoxBoundary.Vanishes (BoxBoundary.familyRegion
      (Sweep.pairSet (locus n P) (onVector n (radial n))) (Sweep.pairedCost n)) M c)
    (hp : ∀ i < (L+1)^(n+2), (p i).natAbs < 2^d)
    (hc : ∀ i < (M+1)^(n+n+3), (c i).natAbs < 2^h)
    (ld : (2^(firstBits d) : ℝ) ≤ r) (lh : (2^(firstBits h) : ℝ) ≤ r) :
    Safe n P r := by
  rw [radial_eq] at vp vc
  have ext := BoxBoundary.law (BoxBoundary.realizes_region _ _) vp
  have law := BoxBoundary.family_law (BoxBoundary.realizes_family _ _) vc
  apply safe_of
  · obtain ⟨u,hu,nz⟩ := BoxBoundary.rows_nonzero a
    exact ext.no_extrema _ fun v hv => ⟨u,hu,
      large_ne nz (fun _ hj => (hp _ (digit hu hj)).le) (room_at ld hv)⟩
  · obtain ⟨hu,hj,live,lo⟩ := Sweep.Pick.pair_ok (BoxBoundary.cube_nonzero b)
    intro t ht
    have clear := large_ne live (fun _ hi => (hc _ (digit (digit hu hj) hi)).le) (room_at lh ht)
    obtain ⟨δ,pos,ok⟩ := Sweep.two_gap_at
      (g:=fun j i => (BoxBoundary.cube (n+n) M c
        (Sweep.Pick.u ((M+1)^(n+n+1)) M M (BoxBoundary.cube (n+n) M c)) j i : ℝ))
      hj (fun l hl i hi => by rw [lo l hl i hi,Int.cast_zero]) clear
    refine ⟨δ,pos,?_⟩
    filter_upwards [ok] with z good
    intro v vp vs best
    exact good v vp vs (Sweep.paired_law (fun z => (law z).low) z v best _ hu)

theorem safe_space {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    ∃ d : X → ℕ, Short s d ∧ ∀ x, Safe (n x) (P x) (2^(d x)) := by
  obtain ⟨L,p,hL,hp',a⟩ := SectionTerms.ordinary hn hp (radial_space hn)
  obtain ⟨M,c,hM,hc,b⟩ := SectionTerms.paired hn hp (radial_space hn)
  obtain ⟨d,hd,bd⟩ := IntFamily.width hp' (hL.succ.radixPow hn.unarySucc.unarySucc)
  obtain ⟨h,hh,bh⟩ := IntFamily.width hc
    (hM.succ.radixPow (hn.unaryAdd hn).unarySucc.unarySucc.unarySucc)
  refine ⟨fun x => d x + h x + 2,(hd.add hh).add (Short.const s 2),fun x => ?_⟩
  apply safe (a x).1 (b x).1 (a x).2 (b x).2 (bd x) (bh x)
  · apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    change d x + 2 ≤ d x + h x + 2
    omega
  · apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    change h x + 2 ≤ d x + h x + 2
    omega

#print axioms safe_of
#print axioms safe_space
end
end FiniteDrawing.FiniteZero.ContactRadius
