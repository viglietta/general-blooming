import SolverParamSplit
import SolverSelect
import SolverRadixSpace

namespace Bridge.Workspace.Param
open Complexity Finset
open Emit (ones)

def blocks (k M N : ℕ) (c : Polar.Table) (u l : ℕ) :=
  c (l/(N+1)*(M+1)^k+u) (l%(N+1))

def lastBlock (k M N : ℕ) (c : Polar.Table) :=
  Walk.pick (blocks k M N c) ((M+1)^k) ((M+1)*(N+1))

theorem blocks_at (k M N : ℕ) (c : Polar.Table) (u i j : ℕ) (hj : j ≤ N) :
    blocks k M N c u (i*(N+1)+j) = c (i*(M+1)^k+u) j := by
  have h := Nat.lt_succ_of_le hj
  rw [blocks,Nat.add_comm (i*(N+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt h,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

private theorem block_lt {i M j N : ℕ} (hi : i ≤ M) (hj : j ≤ N) :
    i*(N+1)+j < (M+1)*(N+1) := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) (i*(N+1)))
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)

theorem lastBlock_leading (k M N : ℕ) (c : Polar.Table)
    (nz : ∃ u < (M+1)^(k+1), ∃ b ≤ N, c u b ≠ 0) :
    Leading k M N c (lastBlock k M N c / (N+1)) (lastBlock k M N c % (N+1)) := by
  let l := lastBlock k M N c
  have lt : l < (M+1)*(N+1) :=
    Walk.pick_lt _ _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have right := Nat.mod_lt l (Nat.succ_pos N)
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr lt),
    Nat.le_of_lt_succ right,?_,?_⟩
  · apply Walk.pick_nonzero (blocks k M N c) ((M+1)^k) ((M+1)*(N+1))
    obtain ⟨u,hu,b,hb,ne⟩ := nz
    have pos : 0 < (M+1)^k := pow_pos (Nat.succ_pos _) _
    have bound : u/(M+1)^k ≤ M := by
      rw [pow_succ'] at hu
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hu)
    refine ⟨u%(M+1)^k,Nat.mod_lt _ pos,u/(M+1)^k*(N+1)+b,block_lt bound hb,?_⟩
    rw [blocks_at _ _ _ _ _ _ _ hb,Nat.div_add_mod']
    exact ne
  · intro p i hi j hj high
    have eq := Nat.div_add_mod' l (N+1)
    have big : l < i*(N+1)+j := by
      rcases high with lt'|⟨e,gt⟩
      · have h : (l/(N+1)+1)*(N+1) ≤ i*(N+1) := Nat.mul_le_mul_right _ lt'
        rw [Nat.succ_mul] at h
        refine lt_of_eq_of_lt eq.symm ?_
        exact (Nat.add_lt_add_left right _).trans_le (h.trans (Nat.le_add_right _ _))
      · subst i
        exact lt_of_eq_of_lt eq.symm (Nat.add_lt_add_left gt _)
    refine sum_eq_zero fun u hu => ?_
    have z := Walk.pick_high (blocks k M N c) ((M+1)^k) ((M+1)*(N+1))
      u (i*(N+1)+j) (mem_range.mp hu) (block_lt hi hj) big
    rw [blocks_at _ _ _ _ _ _ _ hj] at z
    rw [z,Int.cast_zero,zero_mul]

variable {X : Type} {s : X → Word} {k M N : X → ℕ} {c : X → Polar.Table}

theorem lastBlock_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hc : Walk.Entries s c) :
    Short s (fun x => lastBlock (k x) (M x) (N x) (c x)) := by
  have count := hM.succ.radixPow hk
  have A : Walk.Entries s (fun x => blocks (k x) (M x) (N x) (c x)) := by
    intro Y v x u l ctx hu hl
    have b := hN.succ.lift x ctx
    exact hc x ctx (((hl.div b).mul (count.lift x ctx)).add hu) (hl.rem b)
  exact A.pick_column count (hM.succ.mul hN.succ)

theorem select_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hc : Walk.Entries s c)
    (ne : ∀ x, ∃ u < (M x+1)^(k x+1), ∃ b ≤ N x, c x u b ≠ 0) :
    ∃ a b : X → ℕ, Short s a ∧ Short s b ∧
      Walk.Entries s (fun x u j => c x (a x*(M x+1)^(k x)+u) j) ∧
      IntFamily s (fun x u => c x (a x*(M x+1)^(k x)+u) (b x)) ∧
      ∀ x, Leading (k x) (M x) (N x) (c x) (a x) (b x) := by
  have l := lastBlock_space hk hM hN hc
  have ha := l.div hN.succ
  have hb := l.rem hN.succ
  have offset := ha.mul (hM.succ.radixPow hk)
  refine ⟨_,_,ha,hb,?_,?_,fun x => lastBlock_leading _ _ _ _ (ne x)⟩
  · intro Y v x u j ctx hu hj
    exact hc x ctx ((offset.lift x ctx).add hu) hj
  · intro Y v x u ctx hu
    exact hc x ctx ((offset.lift x ctx).add hu) (hb.lift x ctx)

#print axioms lastBlock_leading
#print axioms select_space
end Bridge.Workspace.Param
