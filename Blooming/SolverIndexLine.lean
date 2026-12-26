import SolverIndexLocal

namespace FiniteDrawing.FiniteZero.Thom
open Filter Topology Set
noncomputable section

theorem signed_near {f : ℝ → ℝ} {a : ℝ} (c : Continuous f) (ne : f a ≠ 0) :
    ∀ᶠ t in 𝓝 a, signed (f t) = signed (f a) := by
  rcases lt_or_gt_of_ne ne with h|h
  · filter_upwards [(c.tendsto a).eventually (gt_mem_nhds h)] with t ht
    rw [signed_negative ht,signed_negative h]
  · filter_upwards [(c.tendsto a).eventually (lt_mem_nhds h)] with t ht
    rw [signed_pos ht,signed_pos h]

theorem signed_pow (x : ℝ) (n : ℕ) : signed (x^n) = (signed x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,signed_pos one_pos]
  | succ n ih => rw [pow_succ,signed_mul,ih,pow_succ]

theorem turn_double (n : ℕ) (u : ℝ) :
    signed u - (-1 : ℤ)^n * signed u = 2 * turn n u := by
  have parity : (-1 : ℤ)^n = (-1 : ℤ)^(n%2) := by
    conv => lhs; rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
    norm_num
  rw [parity,turn]
  split
  · rename_i h
    simp [h]
  · rw [show n%2 = 1 by omega,pow_one]
    ring

theorem Factor.sides {p : Poly} {a u : ℝ} {n : ℕ} (h : Factor p a n u) (ne : u ≠ 0) :
    (∀ᶠ t in 𝓝[<] a, signed (p.eval t) = (-1 : ℤ)^n * signed u) ∧
    (∀ᶠ t in 𝓝[>] a, signed (p.eval t) = signed u) := by
  obtain ⟨g,c,rfl,e⟩ := h
  constructor
  · filter_upwards [self_mem_nhdsWithin,(signed_near c ne).filter_mono nhdsWithin_le_nhds]
      with t ht hs
    rw [e,signed_mul,signed_pow,signed_negative (sub_neg.mpr ht),hs]
  · filter_upwards [self_mem_nhdsWithin,(signed_near c ne).filter_mono nhdsWithin_le_nhds]
      with t ht hs
    rw [e,signed_mul,signed_pow,signed_pos (sub_pos.mpr ht),one_pow,one_mul,hs]

private theorem no_zero {f : ℝ → ℝ} (c : Continuous f) {a b : ℝ} (l : a ≤ b)
    (nz : ∀ t ∈ Icc a b, f t ≠ 0) : signed (f b) = signed (f a) := by
  have left := nz a (left_mem_Icc.mpr l)
  have right := nz b (right_mem_Icc.mpr l)
  rcases lt_or_gt_of_ne left with u|u <;> rcases lt_or_gt_of_ne right with v|v
  · rw [signed_negative u,signed_negative v]
  · obtain ⟨x,hx,h⟩ := intermediate_value_Icc l c.continuousOn ⟨u.le,v.le⟩
    exact (nz x hx h).elim
  · obtain ⟨x,hx,h⟩ := intermediate_value_Icc' l c.continuousOn ⟨v.le,u.le⟩
    exact (nz x hx h).elim
  · rw [signed_pos u,signed_pos v]

theorem telescope {p : Poly} {J : ℝ → ℤ} {a b : ℝ} (S : Finset ℝ)
    (lt : a < b) (inside : ∀ x ∈ S, x ∈ Ioo a b)
    (cover : ∀ x ∈ Icc a b, p.eval x = 0 → x ∈ S)
    (local_eq : ∀ x ∈ S, ∃ n u, Factor p x n u ∧ u ≠ 0 ∧ J x = turn n u) :
    signed (p.eval b) - signed (p.eval a) = 2 * ∑ x ∈ S, J x := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · have e := no_zero (eval_cont p) lt.le (fun x hx z => Finset.notMem_empty x (cover x hx z))
      simp [e]
    let x := S.min' ne
    have mem : x ∈ S := S.min'_mem ne
    obtain ⟨ax,xb⟩ := inside x mem
    obtain ⟨n,u,f,nu,e⟩ := local_eq x mem
    obtain ⟨left,right⟩ := f.sides nu
    have l : ∀ᶠ y in 𝓝[<] x, a < y ∧ y < x :=
      ((lt_mem_nhds ax).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
    obtain ⟨y,⟨ay,yx⟩,ey⟩ := (l.and left).exists
    have ey' := no_zero (eval_cont p) ay.le (by
      intro t ht z
      have h := cover t ⟨ht.1,ht.2.trans ((yx.trans xb).le)⟩ z
      exact (ht.2.trans_lt yx).not_ge (S.min'_le t h))
    have r : ∀ᶠ z in 𝓝[>] x, x < z ∧ z < b :=
      eventually_mem_nhdsWithin.and ((gt_mem_nhds xb).filter_mono nhdsWithin_le_nhds)
    have early : ∀ᶠ z in 𝓝[>] x, ∀ t ∈ S.erase x, z < t := by
      rw [eventually_all_finset]
      intro t ht
      obtain ⟨diff,ht⟩ := Finset.mem_erase.mp ht
      have smaller : x < t := lt_of_le_of_ne (S.min'_le t ht) diff.symm
      exact (gt_mem_nhds smaller).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,⟨xz,zb⟩,ez,first⟩ := (r.and (right.and early)).exists
    have rest := ih _ (Finset.erase_ssubset mem) zb
      (fun t ht => ⟨first t ht,(inside t (Finset.mem_erase.mp ht).2).2⟩)
      (fun t ht zero => Finset.mem_erase.mpr ⟨(xz.trans_le ht.1).ne',
        cover t ⟨((ax.trans xz).le.trans ht.1),ht.2⟩ zero⟩)
      (fun t ht => local_eq t (Finset.mem_erase.mp ht).2)
    rw [← Finset.sum_erase_add _ J mem,e]
    rw [ey] at ey'
    rw [ez] at rest
    linarith only [ey',rest,turn_double n u]

end
#print axioms telescope
end FiniteDrawing.FiniteZero.Thom
