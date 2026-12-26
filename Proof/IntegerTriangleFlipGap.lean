import IntegerTriangleFlip

noncomputable section
namespace SaddleMount.TrianglePair.Flip
open TriangleTree.Deform SaddleShell
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]
variable {p : α → Point} {R : ℝ} {f : β → Quad α} {u v : α → ℝ}
variable {K H : Set (Set α)}

def push (f : β → Quad α) (u : α → ℝ) (i : α) :=
  u i + ∑ j, (f j).amount u * (f j).w i

structure Transfer (f : β → Quad α) (p : α → Point) (R : ℝ)
    (K H : Set (Set α)) : Prop where
  legal : ∀ j, (f j).Legal p R
  old : ∀ j, (f j).face₁ ∈ K ∧ (f j).face₂ ∈ K
  apart : ∀ i j, i ≠ j → (f i).misses (f j).support
  cases : ∀ s ∈ H, (s ∈ K ∧ ∀ j, (f j).misses s) ∨
    ∃ j, s ⊆ (f j).support ∧ (f j).misses s

omit [Fintype α] in
theorem misses_zero {s : Set α} {q : Quad α} (h : q.misses s)
    (a : ∀ i ∉ s, u i = 0) : u q.a = 0 ∨ u q.c = 0 := by
  rcases h with x|x
  · exact .inl (a _ x)
  · exact .inr (a _ x)

theorem Transfer.lift (h : Transfer f p R K H) (w : Allowed H u) :
    ∃ v, Allowed K v ∧ total v = total u ∧ place p v = place p u ∧ push f v = u := by
  obtain ⟨s,t,a⟩ := w.localize
  rcases h.cases s t with ⟨m,n⟩|⟨j,m,n⟩
  · refine ⟨u,⟨w.pos,s,m,a⟩,rfl,rfl,?_⟩
    have e (i) : (f i).amount u = 0 := (h.legal i).zero w.pos (misses_zero (n i) a)
    funext i
    simp [push,e]
  let q := f j
  have r : q.Legal p R := h.legal j
  have outside (i) (d : i ∉ q.support) : q.old u i = 0 := by
    rw [Quad.old,Pi.sub_apply,Pi.smul_apply,r.out i d,smul_zero,sub_zero]
    exact a i (fun e => d (m e))
  have pos := r.positive w.pos
  have t₁ : Allowed K (q.old u) := by
    refine ⟨pos,?_⟩
    rcases r.deleted u with b|d
    · refine ⟨q.face₂,(h.old j).2,?_⟩
      intro i hi
      by_cases e : i = q.b
      · exact e.symm ▸ b
      apply outside
      simp only [Quad.face₂,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      simp only [Quad.support,Set.mem_insert_iff,Set.mem_singleton_iff,e]
      tauto
    · refine ⟨q.face₁,(h.old j).1,?_⟩
      intro i hi
      by_cases e : i = q.d
      · exact e.symm ▸ d
      apply outside
      simp only [Quad.face₁,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      simp only [Quad.support,Set.mem_insert_iff,Set.mem_singleton_iff,e]
      tauto
  refine ⟨q.old u,t₁,(r.same u).1,(r.same u).2,?_⟩
  funext i
  rw [push,Finset.sum_eq_single j]
  · change q.old u i + q.amount (q.old u) * q.w i = u i
    rw [r.changes w.pos (misses_zero n a),Quad.old,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      sub_add_cancel]
  · intro k _ e
    rw [(h.legal k).zero pos (misses_zero (h.apart k j e) outside),zero_mul]
  · simp

theorem remaining (u v : α → ℝ) : ∀ i, u i - v i ≤ total (rem u v) := by
  intro i
  apply le_trans (sub_le_sub_left (min_le_right _ _) _)
  exact Finset.single_le_sum (f:=rem u v)
    (fun _ _ => sub_nonneg.mpr (min_le_left _ _)) (Finset.mem_univ i)

theorem Transfer.lip (h : Transfer f p R K H) (a : total u = total v) (i : α) :
    push f u i - push f v i ≤ (1 + Fintype.card β * R) * total (rem u v) := by
  let S := total (rem u v)
  have hs : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr (min_le_left _ _))
  have z (j : β) : (f j).amount u * (f j).w i - (f j).amount v * (f j).w i ≤ R*S := by
    have y : |(f j).amount u - (f j).amount v| ≤ R*S := by
      refine abs_le.mpr ⟨?_,(h.legal j).lip hs (remaining u v)⟩
      rw [neg_le,neg_sub]
      apply (h.legal j).lip hs
      rw [show S = total (rem v u) from total_rem a]
      exact remaining v u
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((h.legal j).bounded i)).trans y
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => z j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_sub_distrib] at b
  rw [push,push,add_sub_add_comm,add_mul,one_mul,mul_assoc]
  exact add_le_add (remaining _ _ i) b

theorem Transfer.gap (h : Transfer f p R K H) {d : ℝ} (g : Gap K p d)
    (pos : 0 ≤ d) (r : 0 ≤ R) [Nonempty α] :
    Gap H p (d / (Fintype.card α * (1 + Fintype.card β * R))) := by
  intro a b x y e i j
  obtain ⟨u,s,k,z,rfl⟩ := h.lift x
  obtain ⟨v,t,l,w,rfl⟩ := h.lift y
  have m := k.trans (i.trans (j.symm.trans l.symm))
  have atMost (q : α) :
      push f u q ≤ (1 + Fintype.card β * R) * total (rem u v) := by
    rcases e q with a|b
    · rw [a]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr (min_le_left _ _)))
    · simpa only [b, sub_zero] using h.lip m q
  have big := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => atMost q)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at big
  unfold total at i
  rw [i] at big
  have t₀ := g.homogeneous (s.reduce t) (t.reduce s) reduced (total_rem m)
  rw [place_rem, z, w, ← dist_eq_norm] at t₀
  refine le_trans ?_ t₀
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_assoc,mul_comm (total (rem u v))]
  exact le_mul_of_one_le_right pos big

#print axioms Transfer.lift
#print axioms Transfer.gap
end SaddleMount.TrianglePair.Flip
