import IntegerTriangleDual
noncomputable section
namespace SaddleMount.TrianglePair.Flip
open Set TriangleTree.Deform SaddleShell
open scoped Classical
set_option maxHeartbeats 310000

variable {α β : Type} [Fintype α] [Fintype β] {K : Set (Set α)} {p : α → Point}
    {g : ℝ}

theorem vertex_margin (m : Gap K p g) {i j : α} {s : Set α}
    (a : s ∈ K) (b : i ∈ s) (c : j ∈ s) (n : i ≠ j) :
    g ≤ dist (p i) (p j) := by
  have allowed (x) (u : x ∈ s) : Allowed K (atom x 1) :=
    ⟨fun i => by unfold atom; split <;> simp,s,a,fun i l =>
      ite_eq_right (show i ≠ x by rintro rfl; contradiction)⟩
  have z : Apart (atom i 1) (atom j 1) := by
    intro x
    by_cases h : x = i
    · exact .inr (by simp [atom,h,n])
    exact .inl (by simp [atom,h])
  have h := m _ _ (allowed i b) (allowed j c) z (charge _ _) (charge _ _)
  rwa [weight,weight,one_smul,one_smul] at h

def loss (g M : ℝ) := 2 * (1 + 2*M/g)

theorem ratios {s t x y M : ℝ}
    (hs : 0 < s) (ht : 0 < t) (one : s+t = 1)
    (hg : 0 < g) (lo : g ≤ x) (hi : g ≤ y) (xl : x ≤ 2*M) (yl : y ≤ 2*M)
    (meet : s*x = t*y) :
    1/s+1/t ≤ loss g M := by
  have a : 1/s = 1+x/y := by
    have e : 0 < y := hg.trans_le hi
    field_simp
    linarith only [meet,congrArg (fun z => z*y) one]
  have b : 1/t = 1+y/x := by
    have e : 0 < x := hg.trans_le lo
    field_simp
    linarith only [meet,congrArg (fun z => z*x) one]
  rw [a,b,loss,two_mul]
  exact add_le_add
    (add_le_add le_rfl ((div_le_div_of_nonneg_right xl (hg.le.trans hi)).trans
      (div_le_div_of_nonneg_left (hg.le.trans (lo.trans xl)) hg hi)))
    (add_le_add le_rfl ((div_le_div_of_nonneg_right yl (hg.le.trans lo)).trans
      (div_le_div_of_nonneg_left (hg.le.trans (hi.trans yl)) hg lo)))

omit [Fintype α] in
theorem Cross.ratio {a b c d : α} (z : Cross a b c d p) :
    z.s * dist (p a) (p b) = z.t * dist (p d) (p c) := by
  have e : z.s • (p a - p b) = z.t • (p d - p c) := by
    rw [smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (z.meet.trans (add_comm _ _))
  have q := congrArg norm e
  rwa [dist_eq_norm,dist_eq_norm,← abs_of_pos z.left,← abs_of_pos z.right,← Real.norm_eq_abs,
    ← Real.norm_eq_abs,← norm_smul,← norm_smul]

variable {e : β → Grid4 α} {F : Bool → Set (Set α)}

omit [Fintype β] in
theorem Splits.ratios (h : Splits e F) (d : ∀ i, Centre (e i) p false)
    (m : Gap (F false) p g) (hg : 0 < g)
    {M : ℝ} (world : ∀ i, ‖p i‖ ≤ M) (i : β) :
    1/(d i).s+1/(d i).t ≤ loss g M := by
  have z (x y) : dist (p x) (p y) ≤ 2*M := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (world x) (world y))
  apply Flip.ratios (d i).left (d i).right (d i).full hg _ _ (z _ _) (z _ _) (d i).ratio
  · apply vertex_margin m (h.pairs i false 0)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact fun a => Bool.false_ne_true (h.good i _ _ _ _ a).2
  apply vertex_margin m (h.pairs i false 1)
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  exact fun a => Bool.false_ne_true (h.good i _ _ _ _ a).2

theorem Splits.uniform (h : Splits e F) (d : ∀ i, Centre (e i) p false)
    {R : ℝ} (w : ∀ i, 1/(d i).s + 1/(d i).t ≤ R) :
    Transfer (fun i => (d i).square) p R (F false) (F true) := by
  have a := h.transfer d
  exact ⟨fun i => Centre.legal _ (h.good i) (w i),a.old,a.apart,a.cases⟩

def drop (n m : ℕ) (R : ℝ) := (n:ℝ)*(1 + (m:ℝ)*R)

theorem Splits.effective [Nonempty α] (h : Splits e F) (d : ∀ i, Centre (e i) p false)
    (m : Gap (F false) p g) (hg : 0 < g) {M : ℝ} (world : ∀ i, ‖p i‖ ≤ M) :
    let q := g / drop (Fintype.card α) (Fintype.card β) (loss g M)
    0 < q ∧ Gap (F true) p q := by
  have m₀ := (norm_nonneg _).trans (world (Classical.arbitrary α))
  have u : 0 ≤ loss g M := by unfold loss; positivity
  exact ⟨by unfold drop; positivity,(h.uniform d (h.ratios d m hg world)).gap m hg.le u⟩

#print axioms Splits.effective
end SaddleMount.TrianglePair.Flip
end
